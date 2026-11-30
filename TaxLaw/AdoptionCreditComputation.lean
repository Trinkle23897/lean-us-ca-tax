import TaxLaw.PersonalLimitAccount
import TaxLaw.ChildCarryforward
import TaxLaw.PlacementYear

namespace TaxLaw.BusinessCreditsLaw
open Lean
open PersonalCredit (Adoption FederalChild Cost)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Costs, years and eligibility for one pooled adoption. If present,
    the supplemental findings describe the application and each expense
    date. Multi-year changes of age/status belong in the expense record.
    Amounts assigned to the other parent implement the joint ceiling. -/
structure AdoptionLedger where
  caseFile : Adoption
  supportingFindings : Option ExclusionLaw.PlacementConditions := none
  agi : Int
  excluded911931933 : Nat := 0
  otherClaimantsUse : Nat := 0
  carryOldestFirst : List Nat := [0,0,0,0,0]
  roomAfterPrecedingClaims : Nat
  /-- Gross basis addition, and allowed credit for the same property. -/
  basisLink : Option (Nat × Nat) := none
  findingsAndAllocationVerified : Bool
  deriving Repr, ToJson, FromJson

def placementLimit (current : Bool) := if current then 17280 else 16810
def placementStart (current : Bool) := if current then 259190 else 252150
def placementYear (current : Bool) := if current then 2025 else 2024
def adoptMAGI (x : AdoptionLedger) := (x.agi+x.excluded911931933).toNat
def adoptionForReturn (x : AdoptionLedger) :=
  {x.caseFile with usedExpensesPreviousYears := x.caseFile.usedExpensesPreviousYears+x.otherClaimantsUse}
def matchesFindings (c : Adoption) (a : ExclusionLaw.PlacementConditions) :=
  let r := ExclusionLaw.recognition true a
  a.findings.agency == c.government && r.2.1 == c.jointOrEligibleSeparateAndIdentification &&
    c.costs.all (fun k => k.eligibleAgeOrDisabledAtExpense == r.1) &&
    (c.qualifyingSpecialNeedsChild && c.government != .noFinding &&
      c.foundNoReturnAndNoPlacementWithoutAssistance) == (r.1 && r.2.2)
def specialPlacement (current : Bool) (x : Adoption) :=
  x.domestic && x.qualifyingSpecialNeedsChild && Norms.agencyAccepted current x.government &&
    x.foundNoReturnAndNoPlacementWithoutAssistance && x.finalYear == some (placementYear current)

def priorAdoptionCost (c : Adoption) (v : Cost) :=
  if v.eligibleAgeOrDisabledAtExpense && v.reasonableNecessaryLawfulAdoptionNotSurrogate &&
      !v.otherFederalCreditOrDeduction && PersonalCredit.claimYear c.domestic c.finalYear v.year == some 2024
  then PersonalCredit.atOwnCost v else 0

def placementCredit (current : Bool) (magi : Nat) (c : Adoption) : FederalChild :=
  if current then PersonalCredit.adoption23 magi c else
  let cap := placementLimit false-c.usedExpensesPreviousYears
  let eligible := if c.spousesChild || !c.jointOrEligibleSeparateAndIdentification then 0
    else if specialPlacement false c then cap else min cap ((c.costs.map (priorAdoptionCost c)).sum)
  let reduced := eligible - DRD.ratio (min 40000 (magi-placementStart false)) 40000 eligible
  ⟨eligible,reduced,0,reduced⟩

structure PlacementUse where
  credit : FederalChild
  nonrefundableUsed : Nat
  expired : Nat
  carried : List Nat
  netBasisIncrease : Option Nat
  deriving Repr, DecidableEq, ToJson

def placementLedger (current : Bool) (x : AdoptionLedger) : Option PlacementUse := do
  let c := adoptionForReturn x
  let yr := placementYear current
  guard (x.findingsAndAllocationVerified && x.carryOldestFirst.length == 5 &&
    c.usedExpensesPreviousYears ≤ placementLimit current && c.finalYear.all (· ≤ yr) &&
    c.costs.all (fun k => k.year ≤ yr && k.reimbursedOrFunded ≤ k.amount) &&
    x.supportingFindings.all (matchesFindings c))
  let f := placementCredit current (adoptMAGI x) c
  let credits := x.carryOldestFirst ++ [f.nonrefundable]
  let used := min x.roomAfterPrecedingClaims credits.sum
  let (expired,following) ← ExclusionLaw.carriedChild (credits,used)
  let basis ← x.basisLink.mapM (fun (n,v) => do
    guard (v ≤ used+f.refundable)
    Norms.reducedBasis n v)
  return ⟨f,used,expired,following,basis⟩

def tribalLedger (year : Nat) : AdoptionLedger :=
  let child := Norms.singleAttempt (Norms.deemedExample true)
  let c := {child with
    finalYear := some year,government := .indianTribe,
    costs := child.costs.map (fun k => {k with year})}
  {caseFile := c,supportingFindings := some ExclusionLaw.tribalFinding,agi := 95000,
   roomAfterPrecedingClaims := 4000, findingsAndAllocationVerified := true}

theorem adoption_two_years :
    (placementLedger false (tribalLedger 2024)).map (·.credit) = some ⟨2200,2200,0,2200⟩ ∧
    (placementLedger true (tribalLedger 2025)).map (·.credit) = some ⟨17280,17280,5000,12280⟩ ∧
    (placementLedger true {tribalLedger 2025 with agi := 299190}).map (·.credit.allowed) = some 0 ∧
    (placementLedger true {tribalLedger 2025 with
        carryOldestFirst := [5000,0,0,0,0],otherClaimantsUse := 1280}).map
      (fun r => (r.expired,r.carried,r.credit.refundable)) = some (1000,[0,0,0,0,11000],5000) :=
  by decide +kernel

/-- Reuse Form 8839, the separate employer MAGI and the California
    custody credit. Add the ordinary deposits only after Worksheet B. -/
inductive PlacementFiling where
  | expenses (q : PersonalCredit.Request) (deposits : Option Payments.Prepaid)
  | assisted (q : Norms.Placement) (deposits : Option Payments.Prepaid)
  deriving Repr, ToJson, FromJson

structure AdoptiveAccount where
  employerExclusions : Option (Nat × Nat)
  byChildUS : List FederalChild
  byChildCA : List Nat
  useOrder : PersonalCredit.Waterfall
  refundable : Nat
  expired : Nat
  usCarry : List Nat
  stateUsed : Nat
  caCarry : Nat
  taxes : FamilyClaimAccount
  deriving Repr, DecidableEq, ToJson

def postAdoption (a : PersonalCredit.Application) (x : Personal.Input) (p : Option Payments.Prepaid)
    (excluded : Option (Nat × Nat)) : Option AdoptiveAccount := do
  let pays ← p.mapM (fun w => (Payments.reconcile x a.owner w).toOption)
  let tax ← personalClaimAccount a.owner pays
  return ⟨excluded,a.usByChild,a.caByChild,a.used,a.adoptionRefundable,a.expired2020,
    a.usCarry2021Through2025,a.caUsed,a.caToCarry,tax⟩

def placeChildOnReturn : PlacementFiling → Option AdoptiveAccount
  | .expenses q p => do
    let a ← (PersonalCredit.applyAdoption q).toOption
    postAdoption a q.income p none
  | .assisted q p => do
    let a ← (Norms.assistedReturn q).toOption
    postAdoption a.application (Norms.updatedAdoption q a.usExcluded a.caExcluded).income
      p (some (a.usExcluded,a.caExcluded))

def adoptionFilingRule (k : String) (x : PlacementFiling) : Option (Resolution AdoptiveAccount) := do
  let supported := match x with | .assisted .. => k == "US:137" | .expenses .. => false
  guard (k == "US:23" || supported)
  let r ← placeChildOnReturn x
  return .onlyWhen true r r

theorem adoptionFiling_exact (k : String) (x : PlacementFiling) (a : AdoptiveAccount) :
    resolve (adoptionFilingRule k) x = some a ↔ permits (adoptionFilingRule k) x a :=
  prescribed_effect _ _ _

def specialAdoptionFiling :=
  PlacementFiling.expenses PersonalCredit.olderCredits (some (familyPayments 4000 1000))
def helpedAdoptionFiling :=
  PlacementFiling.assisted (Norms.employerExample 95000) (some (familyPayments 3500 1000))

set_option maxRecDepth 100000
theorem refundable_placement_and_carry :
    (placeChildOnReturn specialAdoptionFiling).map
      (fun z => (z.refundable,z.taxes.additionalChild,z.usCarry.getLast?,z.taxes.balanceDueLessRefund.map Prod.fst)) =
      some (5000,1700,some 12280,some (-10700)) ∧
    (placeChildOnReturn helpedAdoptionFiling).map
      (fun z => (z.employerExclusions,z.byChildUS,z.byChildCA)) =
      some (some (8000,8000),[⟨12000,12000,5000,7000⟩],[2500]) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
