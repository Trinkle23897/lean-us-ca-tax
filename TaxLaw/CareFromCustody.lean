import TaxLaw.CaliforniaWorkCredit
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual (Filing)
open PersonalCredit (CareEvent CareBill Plan)
-- Costs cannot move just because the parents transfer dependency.
-- Only the custodial parent has bills and employer assistance in
-- this scenario. Bills are paid for 2025 services, including amounts
-- covered by the plan. Gross wages are EXCLUSIVE of the assistance.
structure FamilyYear where
  family : Calendar
  custodialCare : List CareEvent
  onTopOfWages : Nat
  qualifiedProgramAssistedOnlyEligibleBills : Bool
  ordinaryFullYearDomesticReturnsAndNoOtherItems : Bool
  deriving Repr,ToJson,FromJson
def services (x : FamilyYear) (b : Bool) := if residentChild x.family b then x.custodialCare else []
def eligibleCharges (ca : Bool) (x : FamilyYear) (b : Bool) :=
    (((services x b).filter (PersonalCredit.coveredCare ca)).map (·.paid)).sum
def planAt (x : FamilyYear) (b : Bool) : Plan :=
  ⟨fileAs x.family b,x.qualifiedProgramAssistedOnlyEligibleBills,(adult x.family b).wage,0,
     eligibleCharges false x b, if residentChild x.family b then x.onTopOfWages else 0⟩
def benefits (x : FamilyYear) (b : Bool) := coveredByPlan (planAt x b)
def wages (x : FamilyYear) (b : Bool) := (adult x.family b).wage + (benefits x b).2
def income (x : FamilyYear) (b : Bool) := wages x b + (adult x.family b).taxableDepositInterest
def listedCosts (x : FamilyYear) (b : Bool) : CareBill :=
  let exempt := (benefits x b).1
  ⟨fileAs x.family b,income x b,(residentChild x.family b).toNat,services x b,
    wages x b,0,exempt,exempt,0⟩
def statute61 (x : FamilyYear) (b : Bool) : List Definitions.Receipt61 :=
  let a := adult x.family b
  [⟨true,.compensation,a.wage + (planAt x b).paidByPlan,(benefits x b).1⟩,
   ⟨true,.interest,a.taxableDepositInterest,0⟩]

theorem assistance_plus_interest (x : FamilyYear) (b : Bool) :
  grossIncome (statute61 x b) = some (income x b) ∧
    (benefits x b).1 + wages x b = (adult x.family b).wage + (planAt x b).paidByPlan := by
  have h := ((one_exclusion (planAt x b) (benefits x b)).mp rfl).1
  simp [grossIncome,statute61,Definitions.included,wages,income]
  omega
def checkedFunds (x : FamilyYear) (b : Bool) :=
  let p := planAt x b
  (p.paidByPlan == 0 ||
     (p.qualifiedPlanAndProvider && p.paidByPlan ≤ p.earned &&
        p.paidByPlan ≤ eligibleCharges true x b && p.paidByPlan ≤ eligibleCharges false x b)) &&
     income x b ≤ 100000
def ordinaryYear (x : FamilyYear) :=
 x.ordinaryFullYearDomesticReturnsAndNoOtherItems && proven x.family &&
 x.custodialCare.all (fun e => e.under13AndEligibleAtService &&
   !e.caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay &&
   !e.disabledSpouseOrEligiblePersonSharesHomeOverHalf) &&
 checkedFunds x true && checkedFunds x false
theorem split_check (x : FamilyYear) (b : Bool) (h : ordinaryYear x) :
   checkedFunds x b ∧ proven x.family ∧ income x b ≤ 100000 := by
  cases b <;> grind [ordinaryYear,checkedFunds]
theorem cost_without_benefit (ca : Bool) (x : FamilyYear) (b : Bool) (h : ordinaryYear x) :
   let d := listedCosts x b
   actualCosts ca d = some (PersonalCredit.allowedCost ca d) ∧
   (benefits x b).1 + PersonalCredit.allowedCost ca d = eligibleCharges ca x b := by
  have c := (split_check x b h).1
  have t := ((one_exclusion (planAt x b) (benefits x b)).mp rfl).1
  have u : (benefits x b).1 ≤ eligibleCharges ca x b := by
    unfold checkedFunds at c
    cases ca <;> grind
  let bill := listedCosts x b
  have eq : PersonalCredit.allowedCost ca bill = eligibleCharges ca x b - (benefits x b).1 := rfl
  refine ⟨?_,?_⟩
  · apply (applied_to_invoice _ _ _).mpr
    change PersonalCredit.allowedCost ca bill + (benefits x b).1 = eligibleCharges ca x b ∧ _ ≤ _
    exact ⟨by omega,Nat.le_refl _⟩
  · change (benefits x b).1 + PersonalCredit.allowedCost ca bill = _; omega

def twoClaims (secondDays : Nat) (transfer : Bool) : FamilyYear :=
  ⟨sharedCase secondDays transfer,[(PersonalCredit.center true).event],0,false,true⟩
end TaxLaw.ParentLaw
