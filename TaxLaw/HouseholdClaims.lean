import TaxLaw.IncomeClaims
import TaxLaw.QualifyingProvider
import TaxLaw.Adoption
import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure RestoreTax where
  item : Definitions.Restoration
  recomputedThroughTaxYear : Bool
  currentOperatingLoss : Nat
  priorOperatingLoss : Nat
  priorCapitalLoss : Nat
  conflictingRegulation : Bool
  deriving Repr, ToJson, FromJson

def restorationRows (ca : Bool) (x : RestoreTax) : List EstimateLine :=
  let q := x.item
  let ok := Definitions.applicable ca q
  let ready := ok && x.recomputedThroughTaxYear
  let y := Definitions.relief ca q
  let prior := ready && y.usePriorReductionAndDisallowOtherDeduction
  let historical := x.priorOperatingLoss > 0 || x.priorCapitalLoss > 0
  let total := baseLine ready y.current ++
    missingEstimate (ok && !ready) "Recompute both methods, including any losses through the restoration year"
  let credit := [clause ready False (Effect.signedDollars (Int.ofNat q.withoutDeduction - q.priorDecrease))]
  let paid := baseLine (ready && y.deemedPaidOnLastPaymentDay>0) y.deemedPaidOnLastPaymentDay ++
     taxLine (ready && y.deemedPaidOnLastPaymentDay>0) "Overpayment on last statutory payment date"
  let excluded := taxUnless q.stockInventoryOrHeldForCustomers
      (!ca && q.refundsRegulatedUtilityRatesByAuthorityCourtOrLitigation) "Inventory and dealer-item exclusion"
  let bar := taxLine prior "Do not take deduction elsewhere"
  let losses := taxLine (ok && historical) (if ca then
      "Use California loss rules and conforming section 1212, only through current year" else
      "Carry prior loss under section 172 or 1212 only through current year")
  let later := taxLine (ready && (historical || x.currentOperatingLoss > 0)) "Subsequent loss use follows selected method"
  let current := baseLine (ready && !prior && x.currentOperatingLoss>0) x.currentOperatingLoss
  let older := baseLine (prior && historical) x.priorOperatingLoss ++ baseLine (prior && historical) x.priorCapitalLoss
  if ca then
    [total,baseLine ready q.withDeduction,credit,paid,excluded,bar,losses,later,current,older,
     taxUnless ok x.conflictingRegulation "Apply consistent Treasury regulations under IRC 1341"]
  else
    [taxLine ok "Claim of right comparison required",
     taxLine q.priorInclusionApparentUnrestrictedRight "Previously included as unrestricted",
     taxLine q.deductibleBecauseRightDisprovedAfterPriorYear "Later disproved right and present deduction",
     baseLine (q.allowed>3000) q.allowed,total,baseLine ready q.withDeduction,credit,
     baseLine ready q.withoutDeduction,baseLine ready q.priorDecrease,
     taxLine ok "1939 Code chapter 1 except subchapter E, and chapter 2 subchapter E",
     paid,excluded,bar,taxLine ok "Adjust losses for comparison",
     baseLine (ok && x.currentOperatingLoss>0) x.currentOperatingLoss ++
       taxLine (ok && x.currentOperatingLoss>0) "Carry current NOL back as permitted by section 172",
     losses,later,current,older]

def returnedAward (ca : Bool) : RestoreTax :=
  let q := Definitions.restoration 3001
  ⟨if ca then q.state else q.federal,true,0,0,0,false⟩

theorem credit_comparison_includes_refund (ca : Bool) (q : RestoreTax) :
    let out := Definitions.relief ca q.item
    Int.ofNat out.current - out.deemedPaidOnLastPaymentDay =
      min (Int.ofNat q.item.withDeduction) (Int.ofNat q.item.withoutDeduction - q.item.priorDecrease) :=
  Definitions.lesser_with_excess ca q.item

structure AdoptionYear where
  child : PersonalCredit.Adoption
  year : Nat
  creditBalance : Nat
  netLeft : Nat
  overlappingDeduction : Nat
  deriving Repr, ToJson, FromJson

def adoptionIn (x : AdoptionYear) :=
  x.year ≥ 1994 && x.child.minorCitizenOrLegalResident && x.child.californiaPublicCustodyAndDecree8612 &&
   x.child.finalYear == some x.year

def adoptionSpend (x : AdoptionYear) (kind : PersonalCredit.AdoptionCost) :=
  ((x.child.costs.filter (fun c => c.year ≤ x.year && c.kind == kind)).map PersonalCredit.atOwnCost).sum

def adoptionBase (x : AdoptionYear) := adoptionSpend x .requiredLicensedOrDSS +
    adoptionSpend x .directTravel + adoptionSpend x .directUninsuredMedical

def adoptionAward (x : AdoptionYear) :=
  if adoptionIn x then (California.adoption [adoptionBase x]).toNat else 0

def adoptedRows (x : AdoptionYear) : List EstimateLine :=
  let good := adoptionIn x
  let a := adoptionAward x
  let pool := a + x.creditBalance
  let cost := fun kind => baseLine good (adoptionSpend x kind)
  [baseLine good a,baseLine good (adoptionBase x),cost .requiredLicensedOrDSS,
   cost .directTravel,cost .directUninsuredMedical,
   taxLine good "Report earlier costs with current decree",
   baseLine (x.year ≥ 1994 && pool>0) (min x.netLeft pool) ++
     baseLine (x.year ≥ 1994 && pool>x.netLeft) (pool-x.netLeft),
   baseLine good (x.overlappingDeduction-a)]

def decreeYear (year : Nat) : AdoptionYear :=
  let child : PersonalCredit.Adoption :=
    ⟨1,true,some 2025,false,true,false,.noFinding,false,0,true,true,
     [⟨2024,4000,0,true,true,false,.requiredLicensedOrDSS⟩,
      ⟨2025,1800,400,true,true,false,.directUninsuredMedical⟩]⟩
  ⟨child,year,if year == 2026 then 1000 else 0,1500,3300⟩

theorem decree_changes_available_credit :
    adoptionAward (decreeYear 2025) = 2500 ∧
    adoptionAward (decreeYear 2026) = 0 ∧
    PersonalCredit.adoptionCA (decreeYear 2025).child = 2500 := by decide +kernel

-- Extra California child rule. Nights are disjoint calendar-year allocations.
structure ChildFacts where
  child152fUnder13 : Bool
  neverMarriedAndApartLastSix : Bool
  supportFromParents : Nat
  allSupport : Nat
  taxpayerDays : Nat
  otherDays : Nat
  yearDays : Nat
  deriving Repr, ToJson, FromJson

def caSupport (c : ChildFacts) :=
  c.neverMarriedAndApartLastSix && c.supportFromParents ≤ c.allSupport &&
    2*c.supportFromParents > c.allSupport

def caCustody (c : ChildFacts) :=
  let n := c.taxpayerDays+c.otherDays
  (c.yearDays == 365 || c.yearDays == 366) && n ≤ c.yearDays && 2*n > c.yearDays

def stateExtraChild (c : ChildFacts) :=
  c.child152fUnder13 && caSupport c && caCustody c && c.taxpayerDays>c.otherDays

structure HouseholdService where
  year : Nat
  bill : PersonalCredit.CareBill
  ownUntaxedActivePay : Nat
  spouseUntaxedActivePay : Nat
  oneChild : Option ChildFacts
  -- For years other than 2025 verify IRC 21 as modified by California.
  otherYearFederalBaseIgnoringLiability : Option Nat
  netAvailable : Nat
  deriving Repr, ToJson, FromJson

def statePercentage (year : Nat) (agi : Int) :=
  if year<2000 || agi>100000 then 0
  else if agi≤40000 then (if year<2003 then 63 else 50)
  else if agi≤70000 then (if year<2003 then 53 else 43)
  else if year<2003 then 42 else 34

def stateBill (q : HouseholdService) :=
  let bill := q.bill
  let events := bill.bills.map fun e => match q.oneChild with
    | none => e
    | some c => {e with caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay := stateExtraChild c}
  {bill with earned := bill.earned + q.ownUntaxedActivePay,
             spouseEarned := bill.spouseEarned + q.spouseUntaxedActivePay, bills := events}

def allowanceForCare (x : HouseholdService) : Option Nat := do
  let b := stateBill x
  guard (!x.oneChild.isSome || b.persons == 1)
  if x.year == 2025 then return (PersonalCredit.stateCare b).toNat
  let n ← x.otherYearFederalBaseIgnoringLiability
  return (n * statePercentage x.year b.federalAGI + 50) / 100

def caregiverRows (q : HouseholdService) : List EstimateLine :=
  let b := stateBill q
  let on : Bool := q.year ≥ 2000
  let early := on && q.year < 2003
  let r := statePercentage q.year b.federalAGI
  let percent := fun (a : Bool) => [clause a False (Effect.rate r 100)]
  let amount := allowanceForCare q
  let valid := on && amount.isSome
  let n := amount.getD 0
  [baseLine valid (min q.netAvailable n) ++ missingEstimate (on && !valid) "Review care sheet and federal equivalent",
   baseLine valid n,percent on, taxLine early "Rates through 2002",percent early,
   taxLine (on && !early) "Rates since 2003", percent (on && !early),
   [clause on False (.signedDollars b.federalAGI)],taxLine on "Limit covered services and earned income",
   baseLine on (PersonalCredit.allowedCost true b),baseLine on b.earned ++ baseLine on b.spouseEarned,
   taxLine (on && q.oneChild.any stateExtraChild) "Treat greater-custody parent as custodial and child as qualifying",
   taxLine (on && q.oneChild.any caSupport) "Support and separation test",
   taxLine (on && q.oneChild.any caCustody) "Parents combined custody exceeds half-year",
   taxLine (q.year == 2021) "Do not use ARPA expansion"]

def returningParent (n : Nat) : HouseholdService :=
  let e := {(PersonalCredit.center true).event with under13AndEligibleAtService := false}
  ⟨2025,⟨.single,70000,1,[e],0,0,0,0,0⟩,70000,0,some ⟨true,true,700,800,n,365-n,365⟩,none,3000⟩

theorem one_night_switch :
    allowanceForCare (returningParent 182) = some 0 ∧
    allowanceForCare (returningParent 183) = some 258 ∧
    allowanceForCare {(returningParent 183) with ownUntaxedActivePay := 0} = some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
