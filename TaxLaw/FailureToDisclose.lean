import TaxLaw.ReadingEveryParagraph
import TaxLaw.TransactionDisclosures
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- An exact quarter cent ($0.0025) suffices for the statutory percentages
-- of a decrease in tax stated in cents. Rounding occurs outside this model.
inductive DisclosureSanction where
  | amountQuarterCents (amount : Nat)
  | componentQuarterCents (amount : Nat)
  | monthsOrYears (years : Nat)
  | standardMet (yes : Bool)
  | counts (chargeable excused : Nat)
  | authority (consequence : String)
  | otherYearNeeded
  | needDate
  deriving Repr,DecidableEq,ToJson

structure Rescission where
  historyOfCompliance : Bool
  unintentionalMistakeOfFactShown : Bool
  inequitable : Bool
  promotesComplianceAndAdministration : Bool
  authorizedDecisionMaker : Bool
  grantedQuarterCents : Option Nat
  deriving Repr,ToJson,FromJson

def discretionAllowed (ca listed : Bool) (a : Rescission) :=
  !listed && a.promotesComplianceAndAdministration &&
    (!ca || (a.historyOfCompliance && a.unintentionalMistakeOfFactShown && a.inequitable))

def rescindedAmount (ca listed : Bool) (a : Rescission) (original : Nat) :=
  if discretionAllowed ca listed a && a.authorizedDecisionMaker then
     min original (a.grantedQuarterCents.getD 0)
  else 0

theorem listed_cannot_rescind (ca : Bool) (a : Rescission) (amount : Nat) :
    rescindedAmount ca true a amount=0 := by simp [rescindedAmount,discretionAllowed]

structure Nondisclosure where
  deal : Designation
  individual : Bool
  requiredInformationOmitted : Bool
  taxableIncomeCents : Nat
  actualOrIfRespectedReductionCents : Nat
  assessmentYear : Nat
  secReportOrConsolidated : Bool
  enhanced6662A : Bool
  gross6662hAndEnhancedButForCoordination : Bool
  failedRequiredSECDisclosure : Bool
  relief : Rescission
  deriving Repr,ToJson,FromJson

def minimumForOmission (ca individual : Bool) :=
  400 * (if ca then (if individual then 1250 else 2500) else (if individual then 5000 else 10000))

def maximumForOmission (ca listed individual : Bool) :=
  let dollars := if ca then
    if listed then (if individual then 15000 else 30000) else (if individual then 5000 else 15000)
  else
    if listed then (if individual then 100000 else 200000) else (if individual then 10000 else 50000)
  dollars * 400

def penalizableOmission (ca : Bool) (x : Nondisclosure) :=
  reportableDeal ca x.deal && x.requiredInformationOmitted &&
    (!ca || (x.taxableIncomeCents>20000000 && x.assessmentYear≥2016))

def omissionGross (ca : Bool) (x : Nondisclosure) :=
  if penalizableOmission ca x then
    let limited := min (maximumForOmission ca (listedDeal ca x.deal) x.individual)
       (3*x.actualOrIfRespectedReductionCents)
    max (minimumForOmission ca x.individual) limited
  else 0

def omissionPenalty (ca : Bool) (x : Nondisclosure) :=
  let total := omissionGross ca x
  total-rescindedAmount ca (listedDeal ca x.deal) x.relief total

def mustTellSEC (x : Nondisclosure) :=
  x.secReportOrConsolidated && reportableDeal false x.deal &&
    ((listedDeal false x.deal && omissionPenalty false x>0) || x.enhanced6662A ||
       x.gross6662hAndEnhancedButForCoordination)

theorem limited_at_floor_and_ceiling (ca : Bool) (x : Nondisclosure)
    (h : penalizableOmission ca x) :
    minimumForOmission ca x.individual ≤ omissionGross ca x ∧
    omissionGross ca x ≤ maximumForOmission ca (listedDeal ca x.deal) x.individual := by
  simp only [omissionGross,h,↓reduceIte]
  generalize listedDeal ca x.deal = listed
  generalize x.individual = individual
  cases ca <;> cases listed <;> cases individual <;> simp [maximumForOmission,minimumForOmission] <;> omega

theorem no_state_disclosure_fine (x : Nondisclosure) (h : x.taxableIncomeCents≤20000000) :
  omissionPenalty true x=0 := by simp [omissionPenalty,omissionGross,penalizableOmission,Nat.not_lt.mpr h]

def noRescission : Rescission := ⟨false,false,false,false,false,none⟩
def highReduction (income : Nat) : Nondisclosure :=
  ⟨⟨true,true,false,false⟩,true,true,income,24000000,2025,false,false,false,false,noRescission⟩

theorem same_omission_different_caps :
  omissionPenalty false (highReduction 20000000)=400*100000 ∧
  omissionPenalty true (highReduction 20000000)=0 ∧
  omissionPenalty true (highReduction 20000001)=400*15000 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
