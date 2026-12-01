import TaxLaw.CheckCorporateSeparateDuties
import TaxLaw.ContractsMeeting7702
import TaxLaw.OnlyQualifiedProtection

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open DefinitionLaw (MustCount Covered ApprovedCare Rule844)

inductive InsuranceReference where
  | life7702 | mec7702A | care7702B | changeTo7702BBy844
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PolicyQuery where
  | incorporation (provision : InsuranceReference)
  | lifetime (facts : DefinitionLaw.Lifetime)
  | care (facts : Covered)
  | valueCharges (facts : DefinitionLaw.Charges)
  deriving Repr,ToJson,FromJson

inductive InsuranceResult where
  | adoptedSubjectToStateExceptions (effect : Bool)
  | coverage (tests : Conform.TestedPolicy)
  | careAccepted (eligible : Bool)
  | riderTerms (rider : DefinitionLaw.RiderRules)
  deriving Repr,DecidableEq,ToJson

def incorporatedPolicy (p : InsuranceReference) :=
  p != .changeTo7702BBy844

def StatePolicy (p : InsuranceReference) :=
  p = .life7702 ∨ p = .care7702B ∨ p = .mec7702A

theorem no_section_844_amendment (p : InsuranceReference) : incorporatedPolicy p ↔ StatePolicy p := by
  cases p <;> simp [incorporatedPolicy,StatePolicy]

def policyGap := "核实合同生效年度、旧合同过渡、完整精算测试历史和适用法规"
def insuranceUnderEitherPart : PolicyQuery → Outcome InsuranceResult
  | .incorporation p => .ordinary (.adoptedSubjectToStateExceptions (incorporatedPolicy p))
  | .lifetime q => identified .coverage (finding policyGap (DefinitionLaw.lifeAt q))
  | .care c => identified .careAccepted (finding policyGap (some (DefinitionLaw.filterPlan c)))
  | .valueCharges q => identified .riderTerms (finding policyGap (DefinitionLaw.termsOfRider true q))

def InsuranceMeaning (q : PolicyQuery) (y : Outcome InsuranceResult) :=
  match q with
  | .incorporation p => ∃ b : Bool, (b = true ↔ StatePolicy p) ∧ y = Outcome.ordinary (InsuranceResult.adoptedSubjectToStateExceptions b)
  | .lifetime l => Assigned InsuranceResult.coverage (Finding policyGap (MustCount l)) y
  | .care c => Assigned InsuranceResult.careAccepted (Finding policyGap (fun b => b = true ↔ ApprovedCare c)) y
  | .valueCharges v => Assigned InsuranceResult.riderTerms (Finding policyGap (Rule844 true v)) y

theorem insurance_references (q : PolicyQuery) (y : Outcome InsuranceResult) :
    insuranceUnderEitherPart q = y ↔ InsuranceMeaning q y := by
  cases q with
  | incorporation p =>
    simp only [InsuranceMeaning,←no_section_844_amendment,insuranceUnderEitherPart]
    cases incorporatedPolicy p <;> simp [eq_comm]
  | lifetime q => exact assigned (found (DefinitionLaw.required_times q)) InsuranceResult.coverage y
  | care q => exact assigned (found (DefinitionLaw.qualified_terms q)) InsuranceResult.careAccepted y
  | valueCharges q => exact assigned (found (DefinitionLaw.before_and_after true q)) InsuranceResult.riderTerms y

def insuranceRule := rule InsuranceMeaning insuranceUnderEitherPart insurance_references
  (.valueCharges (DefinitionLaw.extraRider .life))

theorem california_life_rider :
    insuranceUnderEitherPart (.valueCharges (DefinitionLaw.extraRider .life)) =
      .ordinary (.riderTerms ⟨.appliesToSection,6000,1000⟩) ∧
    insuranceUnderEitherPart (.valueCharges (DefinitionLaw.extraRider .ordinaryAnnuity)) =
      .ordinary (.riderTerms ⟨.outsideRule,0,0⟩) := by decide +kernel
end TaxLaw.CheckCorporate
