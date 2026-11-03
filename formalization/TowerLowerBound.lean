module

public import TowerLowerBound.Model
public import TowerLowerBound.Optimum
public import TowerLowerBound.Lazification
public import TowerLowerBound.Counts
public import TowerLowerBound.Digits
public import TowerLowerBound.Labels
public import TowerLowerBound.ComparisonMap
public import TowerLowerBound.OuterGeometry
public import TowerLowerBound.SetChasing
public import TowerLowerBound.MicroInteraction
public import TowerLowerBound.Certificate
public import TowerLowerBound.Target
public import TowerLowerBound.LowerBound

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
