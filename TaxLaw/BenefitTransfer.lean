import TaxLaw.CaliforniaAdoption
namespace TaxLaw.Norms
open Lean
open PersonalCredit
-- One child, adoption final in 2025. The included prior
-- benefits are for a foreign adoption finalized this year.
structure Placement where
  ordinaryWages : Nat
  domesticAtStart : Bool
  found : Finding
  publicCustodyInCalifornia : Bool
  costsByLicensedAgency : Nat
  governmentPaid : Nat
  currentT : Nat
  taxedForeignBenefitsInPriorYears : Nat
  previouslyUsedCreditCosts : Nat
  previouslyUsed137 : Nat
  employerProgram : Plan137
  sEmployer : Bool
  stockBP : Nat
  voteBP : Nat
  stateTribalConformity : Option Bool
  verifiedSingleChildStatusCostsPlanPayrollAndNoOtherIssues : Bool
  deriving Repr,ToJson,FromJson

def eligible137 (x : Placement) :=
  employeeEligible137 x.employerProgram x.sEmployer x.voteBP x.stockBP
def funded (x : Placement) := x.currentT+x.taxedForeignBenefitsInPriorYears+x.governmentPaid
def singleAttempt (x : Placement) : Adoption :=
  ⟨1,x.domesticAtStart,some 2025,false,true,x.found.citizenOrResident,x.found.agency,
    x.found.cannotOrShouldNotReturnHome && x.found.specificFactorPreventsPlacementWithoutAssistance,
    x.previouslyUsedCreditCosts,true,x.publicCustodyInCalifornia,
    [⟨2025,x.costsByLicensedAgency,funded x,true,true,false,.requiredLicensedOrDSS⟩]⟩
def worksheet137 (x : Placement) : Benefits :=
  let pool := x.currentT+x.taxedForeignBenefitsInPriorYears
  ⟨singleAttempt x,eligible137 x,x.ordinaryWages+pool,pool,x.previouslyUsed137,x.currentT⟩
theorem finding_effect (x : Placement) :
    specialNeeds (singleAttempt x) = (x.domesticAtStart && assistanceNeeded x.found true) := by
  cases a : x.found.agency <;> simp [specialNeeds,singleAttempt,assistanceNeeded,agencyAccepted,a] <;> grind
theorem ordinary_program (x : Placement) (notSpecial : specialNeeds (singleAttempt x) = false)
    (ok : funded x ≤ x.costsByLicensedAgency) :
    qualifiedExpense (singleAttempt x) + exclusion137 (worksheet137 x) +
        x.governmentPaid ≤ x.costsByLicensedAgency := by
  have c : qualifiedExpense (singleAttempt x) ≤ x.costsByLicensedAgency - funded x := by
    simp only [qualifiedExpense,notSpecial,Bool.false_eq_true,ite_false]
    simp [singleAttempt,eligibleSpend,claimYear,atOwnCost];omega
  have b : exclusion137 (worksheet137 x) ≤ x.currentT+x.taxedForeignBenefitsInPriorYears := by
    simp only [exclusion137,worksheet137,notSpecial,Bool.false_eq_true,ite_false,adoptionAllowed]
    split <;> omega
  unfold funded at *;omega

def updatedAdoption (x : Placement) (excludedUS excludedCA : Nat) : PersonalCredit.Request :=
  let q := fileAdoption false
  let t := q.income
  let total := x.ordinaryWages+x.currentT
  let fed := (x.ordinaryWages:Int)+priorBenefits x.currentT x.taxedForeignBenefitsInPriorYears excludedUS
  let h := {t.base.household with wages := fed}
  let c := {t.base.california with adjustments :=
      {otherAdditions := (excludedUS-excludedCA:Nat),otherSubtractions := (excludedCA-excludedUS:Nat)}}
  let e := {t with
     base := {t.base with household := h,california := c},
     wageBases := some ⟨⟨min 176100 total,total⟩,⟨0,0⟩⟩}
  {q with income := e,cases := [singleAttempt x]}
theorem box_separation (x : Placement) (u s : Nat) :
    let y := (updatedAdoption x u s).income
    y.base.household.wages+u=x.ordinaryWages+x.currentT ∧
    y.wageBases.map Wages.medicare = some (x.ordinaryWages+x.currentT) ∧
    y.base.california.adjustments.otherAdditions-y.base.california.adjustments.otherSubtractions=(u:Int)-s := by
  simp [updatedAdoption,priorBenefits,Wages.medicare];omega
end TaxLaw.Norms
