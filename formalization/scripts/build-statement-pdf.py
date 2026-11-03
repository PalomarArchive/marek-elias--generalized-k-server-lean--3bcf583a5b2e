#!/usr/bin/env python3
"""Compile docs/results.tex with Tectonic, XeLaTeX or LuaLaTeX on PATH.

Build products are temporary; only docs/results.pdf is copied into the tree.
The Unicode Lean listings require the Adwaita Mono font.
"""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
source = root / 'docs/results.tex'
challenge = (root / 'formalization/Challenge.lean').read_text()
expected_names = {
    'full_line_tower_lower_bound',
    'fsc_standard_weighted',
    'refined_tower_standard_weighted',
}
found_names = set()
for block in re.findall(r'\\begin\{LeanStatement\}\n(.*?)\\end\{LeanStatement\}',
                        source.read_text(), re.S):
    declaration = block.rstrip('\n')
    if not declaration.startswith('theorem '):
        continue
    name = declaration.split()[1]
    original = re.search(r'^theorem ' + re.escape(name) + r'\b.*?(?=\n\n|\Z)',
                         challenge, re.M | re.S)
    if original is None or declaration != original.group():
        raise SystemExit(f'PDF declaration differs from Challenge.lean: {name}')
    if name in found_names:
        raise SystemExit(f'Duplicate PDF declaration: {name}')
    found_names.add(name)
if found_names != expected_names:
    raise SystemExit(f'PDF theorem declarations are missing or unexpected: {found_names}')
print('Verified all three verbatim declarations against Challenge.lean.', flush=True)
with tempfile.TemporaryDirectory(prefix='kserver-latex-') as output:
    if compiler := shutil.which('tectonic'):
        commands = [[compiler, '--keep-logs', '--outdir', output, str(source)]]
    elif (compiler := shutil.which('latexmk')) and shutil.which('xelatex'):
        commands = [[compiler, '-xelatex', '-interaction=nonstopmode',
                     '-halt-on-error', f'-outdir={output}', str(source)]]
    elif compiler := (shutil.which('xelatex') or shutil.which('lualatex')):
        commands = [[compiler, '-interaction=nonstopmode', '-halt-on-error',
                     f'-output-directory={output}', str(source)]] * 2
    else:
        raise SystemExit('Install Tectonic, XeLaTeX or LuaLaTeX and rerun.')
    for command in commands:
        subprocess.run(command, cwd=source.parent, check=True)
    log = Path(output, 'results.log').read_text(errors='replace')
    if any(message in log for message in
           ('Overfull \\hbox', 'Overfull \\vbox', 'There were undefined references',
            'Missing character:')):
        raise SystemExit('LaTeX layout/reference warnings need attention:\n' + log)
    shutil.copyfile(Path(output, 'results.pdf'), source.with_suffix('.pdf'))
print(source.with_suffix('.pdf'))
