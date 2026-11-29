import TaxLaw.ContactAssessment
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
abbrev Filing := TaxCode.Individual.Filing
structure IncomeType where
  taxableWagesDividendsInterestAndPension : Nat
  additionalPermittedW2GrantsAndCapitalDistributions : Nat
  status : Filing
  fullYearResidentNotBlind : Bool
  claimedDependents : Nat
  canBeClaimed : Bool
  mustUseModifiedStandard : Bool
  onlyBookletTypesCreditsAndPayments : Bool
  standardNoAdjustments : Bool
  statusSeparateIncomeCategoriesAndAllOtherRestrictionsChecked : Bool
  deriving Repr,ToJson,FromJson
def ceiling : Filing → Nat
 | .single | .hoh => 100000
 | .mfj | .qss => 200000
 | .mfs => 0
def dependentGate : Filing → Nat
 | .single => 18956
 | .mfj | .qss => 37862
 | .hoh => 26762
 | .mfs => 0
def legalBand (q : IncomeType) :=
  q.status != .mfs && q.taxableWagesDividendsInterestAndPension ≤ ceiling q.status
def guideIncome (q : IncomeType) :=
  q.taxableWagesDividendsInterestAndPension+q.additionalPermittedW2GrantsAndCapitalDistributions
def dependentRule (q : IncomeType) :=
 !q.canBeClaimed || (guideIncome q > dependentGate q.status && q.claimedDependents==0 && !q.mustUseModifiedStandard)
def filingGuide (q : IncomeType) :=
 q.status != .mfs && guideIncome q ≤ ceiling q.status && dependentRule q && q.claimedDependents ≤ 3 &&
 q.fullYearResidentNotBlind && q.onlyBookletTypesCreditsAndPayments && q.standardNoAdjustments
theorem form_within_band (q : IncomeType) (h : filingGuide q) : legalBand q := by
 simp only [filingGuide,guideIncome,legalBand,Bool.and_eq_true,decide_eq_true_eq] at *
 grind
def shortOption : Article "CA:19582.5" := ⟨onFacts legalBand⟩
structure TwoTests where
  sectionIncomeAndStatusTest : Bool
  bookletIncome : Nat
  withinBookletDependentTest : Bool
  eligibleUnderTheseInstructions : Bool
  deriving Repr,DecidableEq,ToJson
def shortReturn (q : IncomeType) : Except String TwoTests := do
 if !q.statusSeparateIncomeCategoriesAndAllOtherRestrictionsChecked ||
    (q.mustUseModifiedStandard && !q.canBeClaimed) then
    throw "Verify independent 2025 filing status, income definition, adjustments and all listed form conditions."
 return ⟨legalBand q,guideIncome q,dependentRule q,filingGuide q⟩
def shortCase (wages distribution : Nat) (ownDependent : Bool := false) : IncomeType :=
  ⟨wages,distribution,.single,true,0,ownDependent,false,true,true,true⟩
theorem disallowed_by_form :
   legalBand (shortCase 100000 1) ∧ filingGuide (shortCase 100000 1)=false := by decide
def withInterest (x : Examination.FamilyLoan) :=
 shortCase (100000 + Examination.rounded (Examination.incomeUnits x) 10000) 0
theorem above_shorthand (x : Examination.FamilyLoan)
    (h : Examination.rounded (Examination.incomeUnits x) 10000>0) :
    legalBand (withInterest x) = false := by
 have k : ¬ 100000 + Examination.rounded (Examination.incomeUnits x) 10000 ≤ 100000 := by omega
 simp [legalBand,withInterest,shortCase,ceiling,k]
end TaxLaw.TaxableYear
