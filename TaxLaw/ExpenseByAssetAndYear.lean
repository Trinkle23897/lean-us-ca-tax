import TaxLaw.TreatmentFacilityBasis
import TaxLaw.PurchasesAndVehicleLimits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive ImprovementKind where
  | none | qip | roof | hvac | fireAndAlarm | security
  deriving Repr,ToJson,FromJson,DecidableEq

inductive Shares179 where
  | sole | separate (agreedShare : Option Nat) | corporateMember (allocated : Nat)
  | partnershipOrS (owner : Bool) | estateOrTrust
  deriving Repr,ToJson,FromJson,DecidableEq

-- The 2025 base and the 2026 indexed amounts from Publication 946.
structure YearAmounts179 where
  limit : Nat
  begins : Nat
  vehicle : Nat
  deriving Repr,DecidableEq

def limits179 (ca : Bool) (year : Nat) : Option YearAmounts179 :=
  if year<2025 || year>2026 then none
  else if ca then some ⟨25000,200000,25000⟩
  else if year==2025 then some ⟨2500000,4000000,31300⟩
  else some ⟨2560000,4090000,32000⟩

structure Asset179 where
  purchased : ExpenseLaw.Acquisition
  vehicle : Option ExpenseLaw.SUV
  kind : Machine.Object
  improvement : ImprovementKind := .none
  laterImprovementNonresidential : Bool := false
  electedReal : Bool := false
  inherited : Bool := false
  requestedCost : Option Nat := none
  specifiedItemAndPortion : Bool := true
  filedOnReturn : Bool := true
  prescribedManner : Bool := true
  validPriorRevocation : Bool := false
  subsequentLossOfPredominantUse : Bool := false
  deriving Repr,ToJson,FromJson

def real179 (a : Asset179) :=
  a.improvement==.qip || (a.laterImprovementNonresidential && a.improvement != .none)

def itemIncluded (ca : Bool) (a : Asset179) :=
  match a.kind with
  | .tangible1245 => true
  | .suv => a.vehicle.isSome
  | .offShelfSoftware | .lodgingExpansion => !ca
  | .expansionRealProperty => !ca && a.electedReal && real179 a
  | .ineligible => false

def purchased179 (ca : Bool) (a : Asset179) :=
  if itemIncluded ca a && !a.inherited then ExpenseLaw.expensesOnPurchase a.purchased else 0

def selectable179 (ca : Bool) (a : Asset179) (r : YearAmounts179) :=
  let p := purchased179 ca a
  if a.vehicle.any ExpenseLaw.suv then min r.vehicle p else p

structure Election179 where
  year : Nat
  item : Asset179
  claimant : Shares179
  allOtherPlacedInServiceIncludingAggregated : Nat
  otherValidElectionsOfClaimant : Nat
  unexpiredDisallowedUnderLawWhenPlaced : Nat
  activeIncomeBefore179 : Int
  deriving Repr,ToJson,FromJson

def reduced179 (r : YearAmounts179) (p : Nat) := r.limit-(p-r.begins)

def sectionShare179 (k : Shares179) (cap : Nat) :=
  match k with
  | .sole | .partnershipOrS _ => cap
  | .estateOrTrust => 0
  | .separate n => n.getD (cap/2)
  | .corporateMember amount => amount

def filed179 (x : Asset179) :=
  x.specifiedItemAndPortion && x.filedOnReturn && x.prescribedManner && !x.validPriorRevocation

structure Capacity179 where
  allCosts : Nat
  jointCeiling : Nat
  personalCeiling : Nat
  electedItem : Nat
  electedTotal : Nat
  incomeCapped : Nat
  split : Machine.Split
  deriving Repr, DecidableEq

def usable179 (ca : Bool) (q : Election179) : Option Capacity179 := do
  let r ← limits179 ca q.year
  let a := q.item
  let purchases := q.allOtherPlacedInServiceIncludingAggregated + purchased179 ca a
  let cap := reduced179 r purchases
  let personal := sectionShare179 q.claimant cap
  let budget := min personal q.activeIncomeBefore179.toNat
  let other := q.otherValidElectionsOfClaimant
  let perAsset := selectable179 ca a r
  -- With no explicit cost, show the greatest amount that could be elected for this item.
  let request := a.requestedCost.getD (min perAsset (personal-other))
  let chosen := if filed179 a then request else 0
  if personal>cap || other>q.allOtherPlacedInServiceIncludingAggregated || chosen>perAsset ||
      chosen+other>personal || q.claimant==.estateOrTrust then none
  else
    let allNew := chosen+other
    let present := min allNew budget
    let past := min q.unexpiredDisallowedUnderLawWhenPlaced (budget-present)
    some ⟨purchases,cap,personal,chosen,allNew,budget,
       ⟨present,past,allNew-present,q.unexpiredDisallowedUnderLawWhenPlaced-past⟩⟩

theorem same_cost_threshold (ca : Bool) (p : Nat) :
    (limits179 ca 2025).map (fun r => reduced179 r p) = some (Machine.ceiling ca p) := by cases ca <;> simp [limits179,reduced179,Machine.ceiling]

theorem unused_election_follows_owner (ca : Bool) (q : Election179) (r : Capacity179)
    (h : usable179 ca q = some r) :
    r.split.current + r.split.carryFromCurrent = r.electedTotal ∧
    r.split.prior + r.split.carryFromPrior = q.unexpiredDisallowedUnderLawWhenPlaced ∧
    r.split.current + r.split.prior ≤ r.incomeCapped ∧ r.electedTotal ≤ r.personalCeiling := by
  unfold usable179 at h
  cases e : limits179 ca q.year <;> simp [e] at h
  grind

def leaseBed179 (n : Nat) : Election179 :=
  ⟨2025,{purchased := ExpenseLaw.leases 1501,vehicle := some (ExpenseLaw.cargo n),kind := .tangible1245},
    .sole,0,0,0,40000⟩

def paid179 (ca : Bool) (q : Election179) :=
  (usable179 ca q).map (fun r => (r.split.current,r.split.carryFromCurrent))

theorem six_foot_cargo :
    paid179 false (leaseBed179 71) = some (31300,0) ∧
    paid179 false (leaseBed179 72) = some (40000,2000) ∧
    paid179 true (leaseBed179 72) = some (25000,0) ∧
    paid179 false {(leaseBed179 71) with year := 2026} = some (32000,0) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
