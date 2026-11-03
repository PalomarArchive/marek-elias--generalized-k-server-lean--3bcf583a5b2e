#!/usr/bin/env python3
"""Recompile all project proofs and audits without project build-cache imports.

Pinned external dependency artifacts remain available. Challenge is excluded
because it intentionally contains specification holes; Comparator checks it.
The fresh artifacts, per-module logs and source hashes are retained under /tmp.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

project = Path(__file__).resolve().parents[1]
local_bin = project.parent / '.tools/lean-4.35.0-rc2-linux/bin'
lake = str(local_bin / 'lake') if (local_bin / 'lake').exists() else shutil.which('lake')
lean = str(local_bin / 'lean') if (local_bin / 'lean').exists() else shutil.which('lean')
if not lake or not lean:
    raise SystemExit('The pinned Lean/Lake toolchain is required.')
manifest = json.loads((project / 'lake-manifest.json').read_text())
for package in manifest['packages']:
    path = project / '.lake/packages' / package['name']
    revision = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    dirty = subprocess.check_output(
        ['git', '-C', str(path), 'status', '--porcelain', '--untracked-files=no'], text=True).strip()
    if revision != package['rev'] or dirty:
        raise SystemExit(f'Dependency revision or tracked-source mismatch: {package["name"]}')
output = Path(tempfile.mkdtemp(prefix='kserver-fresh-audit-'))
print(f'Fresh output: {output}', flush=True)
normal_output = (project / '.lake/build/lib/lean').resolve()
paths = subprocess.check_output([lake, 'env', 'printenv', 'LEAN_PATH'], cwd=project, text=True).strip().split(os.pathsep)
dependency_paths = [p for p in paths if Path(p).resolve() != normal_output]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *dependency_paths]))
assert str(normal_output) not in env['LEAN_PATH'].split(os.pathsep)
sources = {'.'.join(p.relative_to(project).with_suffix('').parts): p
           for p in project.rglob('*.lean')
           if '.lake' not in p.parts and p.name != 'Challenge.lean'}
hashes = {name: hashlib.sha256(p.read_bytes()).hexdigest() for name, p in sources.items()}
dependencies = {name: set(re.findall(r'^(?:public )?import (?:all )?([\w.]+)', p.read_text(), re.M)) & sources.keys()
                for name, p in sources.items()}

def compile_module(name):
    source = sources[name]
    destination = output / source.relative_to(project).with_suffix('.olean')
    destination.parent.mkdir(parents=True, exist_ok=True)
    log = destination.with_suffix('.log')
    with log.open('w') as stream:
        result = subprocess.run([lean, '-o', str(destination), str(source.relative_to(project))],
                                cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT)
    return result.returncode, str(log)

done, pending, running, records = set(), set(sources), {}, {}
with ThreadPoolExecutor(max_workers=2) as pool:
    while pending or running:
        ready = sorted(name for name in pending if dependencies[name] <= done)
        for name in ready[:2 - len(running)]:
            pending.remove(name)
            running[pool.submit(compile_module, name)] = name
        if not running:
            raise SystemExit(f'Project import cycle or missing prerequisite: {sorted(pending)}')
        completed, _ = wait(running, return_when=FIRST_COMPLETED)
        for job in completed:
            name = running.pop(job)
            code, log = job.result()
            records[name] = {'exit_code': code, 'log': log, 'sha256': hashes[name]}
            if code:
                print(Path(log).read_text(), flush=True)
                raise SystemExit(f'Fresh compilation failed: {name}; artifacts: {output}')
            done.add(name)
            if len(done) % 10 == 0 or len(done) == len(sources):
                print(f'Compiled {len(done)}/{len(sources)}: {name}', flush=True)
for name, path in sources.items():
    if hashlib.sha256(path.read_bytes()).hexdigest() != hashes[name]:
        raise SystemExit(f'Source changed during the audit: {name}')
record = {'completed_utc': datetime.now(timezone.utc).isoformat(),
          'lean_version': subprocess.check_output([lean, '--version'], text=True).strip(),
          'project_output_excluded': str(normal_output),
          'module_count': len(done), 'modules': records}
(output / 'audit-manifest.json').write_text(json.dumps(record, indent=2) + '\n')
print(f'PASS: {len(done)} modules recompiled, including every proof module and audit. '
      f'Manifest: {output / "audit-manifest.json"}', flush=True)
