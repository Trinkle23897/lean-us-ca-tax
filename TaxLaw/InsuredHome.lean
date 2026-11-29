import TaxLaw.GainRollover
namespace TaxLaw.Rebuilding
open Lean
open California
structure Recovery where
  toClaimant : Nat
  directToMortgageHolder : Nat
  adjustedUS : Nat
  adjustedCA : Nat
  deriving Repr, ToJson, FromJson

def realized (c : Recovery) := c.toClaimant+c.directToMortgageHolder
def valueGain (state : Bool) (c : Recovery) :=
  realized c - if state then c.adjustedCA else c.adjustedUS
def noShortfall (c : Recovery) := decide (max c.adjustedUS c.adjustedCA ≤ realized c)

structure Owner where
  acquired : Date
  coverage : Recovery
  previousExclusionMonths : Nat
  peaceMonthsInLastFive : Nat
  jointWithIdenticalOwnershipUseAndEligibility : Bool
  electedOut121Federal : Bool
  acquiredVia1031 : Bool
  deriving Repr, ToJson, FromJson

-- Entire personal dwelling acquired on a single date. Continuously
-- owned and used as the main home, whole-month method. Destruction
-- while the home is occupied is a Reg. §1.121-3(e)(2)(i) event.
def usedMonths (d a : Date) :=
  min 60 ((12*d.year+d.month) - (12*a.year+a.month) - (if d.day < a.day then 1 else 0))

def asSale (day : Date) (h : Owner) : Home.Sale :=
  let n := usedMonths day h.acquired
  let p := Home.Occupant.mk n n false 0 h.previousExclusionMonths h.peaceMonthsInLastFive .unforeseen
  ⟨day,h.acquired,h.acquiredVia1031,h.electedOut121Federal,false,n,p,
     if h.jointWithIdenticalOwnershipUseAndEligibility then some p else none,none,
     ⟨Home.ordinal day - Home.ordinal h.acquired,0,0,0,0⟩,realized h.coverage,0,
     ⟨h.coverage.adjustedUS,0⟩,⟨h.coverage.adjustedCA,0⟩⟩

theorem home_alone (state : Bool) (day : Date) (p : Owner) :
    let s := asSale day p
    let t := Home.compute s state
    s.grossProceeds = p.coverage.toClaimant+p.coverage.directToMortgageHolder ∧
    t.gain = valueGain state p.coverage ∧
    t.excluded ≤ min (Home.limit state s) t.gain ∧
    t.recognized+t.excluded = t.gain := by
  have h := Home.order_and_balance (asSale day p) state
  refine ⟨rfl,?_,?_⟩
  · cases state <;> simp [valueGain,Home.compute,asSale]
  · dsimp at *; omega

inductive NewUse where
  | replacementHome | replacementContents | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Purchase where
  purchasedOrBuiltBy : Date
  purpose : NewUse
  actualCost : Nat
  purchasedToReplaceCostBasis : Bool
  acquiredFromRelated : Bool
  relatedAcquisitionFromUnrelatedWithinWindow : Bool
  deriving Repr, ToJson, FromJson

-- A missing owner denotes a tenant's claim on home contents only.
-- Unscheduled payments are removed from the pool, never from basis
-- in the *other* property. Each item in this interface has a gain
-- or zero, with no personal loss to net or casualty deduction.
structure Policy where
  destroyed : Date
  mainHomeOwner : Option Owner
  federalDisasterAreaAndDamageFromThatEvent : Bool
  unscheduledPersonalPayments : Nat
  scheduledItems : List Recovery
  reinvestment : List Purchase
  elect1033 : Bool
  timelyPermittedSeparateStateElection : Option Bool
  confirmedMainResidenceInsuranceOnlyEqualRegularAndAMTBases : Bool
  confirmedOnlyConversion2025GainCompleteReplacementPlanNoExtensions : Bool
  deriving Repr, ToJson, FromJson

def insured (p : Policy) : List Recovery :=
  (p.mainHomeOwner.map Owner.coverage).toList ++ p.scheduledItems

def pool (p : Policy) := ((insured p).map realized).sum
def grossGain (state : Bool) (p : Policy) := ((insured p).map (valueGain state)).sum
def relief (state : Bool) (p : Policy) :=
  (p.mainHomeOwner.map (fun h => (Home.compute (asSale p.destroyed h) state).excluded)).getD 0

theorem pool_range (state : Bool) (p : Policy) :
    relief state p ≤ grossGain state p ∧ grossGain state p ≤ pool p := by
  have bound : ∀ cs : List Recovery, (cs.map (valueGain state)).sum ≤ (cs.map realized).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons a tail ih =>
      have h : valueGain state a ≤ realized a := Nat.sub_le ..
      simp only [List.map_cons,List.sum_cons]; omega
  refine ⟨?_,bound _⟩
  cases h : p.mainHomeOwner with
  | none => simp [relief,h]
  | some a =>
    have := home_alone state p.destroyed a
    simp [relief,grossGain,insured,h]
    dsimp at *; omega

theorem contents_alone (p : Policy) (absent : p.mainHomeOwner = none) (state : Bool) :
    relief state p = 0 ∧ pool p = (p.scheduledItems.map realized).sum := by
  simp [relief,pool,insured,absent]
end TaxLaw.Rebuilding
