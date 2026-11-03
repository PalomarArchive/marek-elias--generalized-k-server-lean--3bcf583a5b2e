module

public import UpperBound.Target
public import UpperBound.TreeGluing
public import UpperBound.FiberCoupling
public import UpperBound.MaximalCoupling
public import UpperBound.Observations
public import UpperBound.JointLaw
public import UpperBound.Finiteness
public import UpperBound.Checkpoint4
public import UpperBound.Checkpoint5
public import UpperBound.Checkpoint6
public import UpperBound.Checkpoint7
public import UpperBound.Checkpoint8
public import UpperBound.StandardCorollaries
public import UpperBound.CoreRestriction
public import UpperBound.SupportBounds
public import UpperBound.RefinedFinite
public import UpperBound.RefinedFiniteness
public import UpperBound.RefinedTowerFinite
public import UpperBound.RefinedWeighted

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
