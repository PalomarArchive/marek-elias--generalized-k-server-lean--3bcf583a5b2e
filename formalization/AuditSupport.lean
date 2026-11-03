module

public import Lean
import all Mathlib.Topology.Compactness.Compact
public import TowerLowerBound
public import UpperBound
import all TowerLowerBound.Certificate
import all TowerLowerBound.ComparisonMap
import all TowerLowerBound.Counts
import all TowerLowerBound.Digits
import all TowerLowerBound.FiniteAlgorithms
import all TowerLowerBound.HelperGeometry
import all TowerLowerBound.Labels
import all TowerLowerBound.Lazification
import all TowerLowerBound.LineEmbedding
import all TowerLowerBound.LowerBound
import all TowerLowerBound.MicroInteraction
import all TowerLowerBound.MicroRequests
import all TowerLowerBound.MicroRuns
import all TowerLowerBound.MicroTracking
import all TowerLowerBound.Model
import all TowerLowerBound.Optimum
import all TowerLowerBound.OuterGeometry
import all TowerLowerBound.PrefixBound
import all TowerLowerBound.Scales
import all TowerLowerBound.SetChasing
import all TowerLowerBound.SetChasingEpisodes
import all TowerLowerBound.SetChasingRule
import all TowerLowerBound.SetChasingTraces
import all TowerLowerBound.Target
import all TowerLowerBound.TowerGrowth
import all TowerLowerBound.TracePaths
import all UpperBound.ActionPolicy
import all UpperBound.AuxiliaryConversion
import all UpperBound.BalancedParameters
import all UpperBound.BalancedProduct
import all UpperBound.BalancedValue
import all UpperBound.BallQuotients
import all UpperBound.BaselineTransfer
import all UpperBound.BudgetFacts
import all UpperBound.BudgetRemoval
import all UpperBound.BudgetRestart
import all UpperBound.BudgetSearch
import all UpperBound.BudgetState
import all UpperBound.BudgetSteps
import all UpperBound.CanonicalOffline
import all UpperBound.CategoryBudget
import all UpperBound.CategoryMoments
import all UpperBound.CausalConverter
import all UpperBound.Causality
import all UpperBound.Checkpoint4
import all UpperBound.Checkpoint5
import all UpperBound.Checkpoint6
import all UpperBound.Checkpoint7
import all UpperBound.Checkpoint8
import all UpperBound.CodeStability
import all UpperBound.CodedPools
import all UpperBound.CodedProcess
import all UpperBound.Compactness
import all UpperBound.ComponentProfiles
import all UpperBound.Constants
import all UpperBound.CoordinateCore
import all UpperBound.CoreRestriction
import all UpperBound.Coupling
import all UpperBound.CrossFlats
import all UpperBound.DeterministicReplay
import all UpperBound.DistanceQuantizer
import all UpperBound.DyadicScales
import all UpperBound.FeatureReferences
import all UpperBound.FiberCoupling
import all UpperBound.FiniteActionCompactness
import all UpperBound.FiniteBalls
import all UpperBound.FiniteFeatures
import all UpperBound.FiniteLaw
import all UpperBound.FiniteMinimax
import all UpperBound.FiniteProducts
import all UpperBound.FiniteRestriction
import all UpperBound.FiniteTime
import all UpperBound.Finiteness
import all UpperBound.FixedRadialTarget
import all UpperBound.FixedSelector
import all UpperBound.FlatOperations
import all UpperBound.Flats
import all UpperBound.Gluing
import all UpperBound.Hierarchy
import all UpperBound.HistoryObservation
import all UpperBound.IntervalBreakpoints
import all UpperBound.IntervalEnvelope
import all UpperBound.IntervalGrid
import all UpperBound.IntervalIntegral
import all UpperBound.IntervalPolynomial
import all UpperBound.IntervalVertices
import all UpperBound.JointLaw
import all UpperBound.KernelExtension
import all UpperBound.LabelExtension
import all UpperBound.Lazification
import all UpperBound.LegalSupply
import all UpperBound.LinkageThresholds
import all UpperBound.MaximalCoupling
import all UpperBound.Model
import all UpperBound.Moments
import all UpperBound.MovingConverter
import all UpperBound.MovingPoolCertificate
import all UpperBound.NameCode
import all UpperBound.NearestAnchor
import all UpperBound.NormalizedWeights
import all UpperBound.Observations
import all UpperBound.ObservedCode
import all UpperBound.ObservedPools
import all UpperBound.OrderedDecoder
import all UpperBound.OrderedPotential
import all UpperBound.ParameterizedClosure
import all UpperBound.ParameterizedTransfer
import all UpperBound.PartialMoments
import all UpperBound.PayingReplacement
import all UpperBound.PhysicalConversion
import all UpperBound.PhysicalHidden
import all UpperBound.PolicyMixture
import all UpperBound.PoolChangeBudget
import all UpperBound.PoolEncoding
import all UpperBound.PoolKernel
import all UpperBound.PoolRationality
import all UpperBound.PoolService
import all UpperBound.PoolTraceMovement
import all UpperBound.PoolTransport
import all UpperBound.PotentialEnvelope
import all UpperBound.PotentialIntegral
import all UpperBound.PotentialReplacement
import all UpperBound.ProductCouplings
import all UpperBound.ProfileEdges
import all UpperBound.ProfileGeometry
import all UpperBound.ProfileInduction
import all UpperBound.ProfileRank
import all UpperBound.Profiles
import all UpperBound.ProjectedPath
import all UpperBound.QuantizedPools
import all UpperBound.RadialTarget
import all UpperBound.RankConvolution
import all UpperBound.ReferenceHysteresis
import all UpperBound.ReferenceMovement
import all UpperBound.RelationWitness
import all UpperBound.RestrictedOffline
import all UpperBound.RestrictedPolicies
import all UpperBound.RestrictedSpaces
import all UpperBound.RetainedCategories
import all UpperBound.SelectionParameters
import all UpperBound.SelectionRelations
import all UpperBound.Selector
import all UpperBound.SelectorGluing
import all UpperBound.SelectorLocal
import all UpperBound.SingleLinkage
import all UpperBound.Specialization
import all UpperBound.SquaredObservation
import all UpperBound.StandardCorollaries
import all UpperBound.StandardRelations
import all UpperBound.SupportRecurrence
import all UpperBound.SupportBounds
import all UpperBound.SupportProfiles
import all UpperBound.StandardRelationWitness
import all UpperBound.RefinedFiniteness
import all UpperBound.StandardHistory
import all UpperBound.RefinedSelector
import all UpperBound.RefinedParameters
import all UpperBound.RefinedTransfer
import all UpperBound.RefinedClosure
import all UpperBound.RefinedFinite
import all UpperBound.SupportGrowth
import all UpperBound.RefinedTower
import all UpperBound.RefinedFactor
import all UpperBound.RefinedTowerFinite
import all UpperBound.StandardRestriction
import all UpperBound.RefinedCompactness
import all UpperBound.RefinedWeighted
import all UpperBound.Target
import all UpperBound.Trace
import all UpperBound.TrackerLoop
import all UpperBound.TrackerProcess
import all UpperBound.TrackerWeights
import all UpperBound.TransferConstants
import all UpperBound.TransferGeometry
import all UpperBound.TreeGluing
import all UpperBound.UltrametricClosure
import all UpperBound.UltrametricConversion
import all UpperBound.WeightedProfiles
import all UpperBound.WitnessBudget

/-! Audit-only dependency traversal. All project modules are imported with their
private bodies so construction checks cannot silently stop at module boundaries.
External axioms use Lean's public cached transitive collector. This module is
not imported by either proof library or by Solution. -/

public section
namespace ProjectAudit
open Lean
structure State where
  visited : NameSet := {}
  axioms : Array Name := #[]
abbrev M := StateT State CoreM

partial def collect (name : Name) : M Unit := do
  if (← get).visited.contains name then return
  modify fun s => { s with visited := s.visited.insert name }
  let env := (← getEnv).setExporting false
  if !(`GeneralizedKServer).isPrefixOf (privateToUserName name) then
    let axs ← collectAxioms name
    modify fun s => { s with axioms := axs.foldl (fun acc ax =>
      if acc.contains ax then acc else acc.push ax) s.axioms }
    -- Retain the audit of Tychonoff through the product compactness instance.
    if !(``Pi.compactSpace).isPrefixOf (privateToUserName name) &&
        !(``Function.compactSpace).isPrefixOf (privateToUserName name) then return
  let some info := env.find? name
    | throwError "Project dependency missing from audit environment: {name}"
  if let .axiomInfo _ := info then
    modify fun s => { s with axioms := s.axioms.push name }
  let walk (e : Expr) := e.getUsedConstants.forM collect
  walk info.type
  if let some value := info.value? (allowOpaque := true) then walk value
  if let .inductInfo v := info then v.ctors.forM collect
end ProjectAudit
