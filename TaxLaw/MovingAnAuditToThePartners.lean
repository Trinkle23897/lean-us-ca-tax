import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnershipPushOut
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive AdjustmentRequest where
 | pushToPartners (q : PushOut) (rates : RateYear)
 | requestAdjustment (a : AdministrativeChange)
 deriving Repr,ToJson,FromJson

def whoPaysPlan : AdjustmentRequest → Plan AuditOutcome
 | .pushToPartners q rates =>
   let moved := effectivePush q
   let tier := moved && passThroughTier q.owner
   let endTaxpayer := moved && !tier && usableYears q
   let pass := tier && q.tierPushesFurther
   let increase := endTaxpayer && ((q.affected::intervening q).any (fun y => differenceOnReturn y>0))
   ⟨"US:6226",[
    [clause True False (.check (moved))],
    [clause True False (.check (elected6226 q)),
     clause True False (.deadline (lastByDays q.noticeOfFinalAdjustment 45 q.applicableClosures))],
    [clause True False (.check (delivered6226 q)),
     clause True False (.deadline (lastByDays q.finalDetermination 60 q.applicableClosures))],
    [clause moved False (.instruct "Partnership not assessed or collected on this imputed underpayment. Partners take adjustments into account."),
     clause (elected6226 q) False (.instruct "Revocation requires IRS consent.")],
    [clause endTaxpayer False (.year q.yearOfStatement),
     clause endTaxpayer False (.cents (partnerChange q)),
     clause (moved ∧ ¬tier ∧ ¬usableYears q) False .dateOrTimeFactsNeeded],
    [clause endTaxpayer False (.cents (partnerChange q))],
    [clause endTaxpayer False (.cents (differenceOnReturn q.affected))],
    [clause endTaxpayer False (.cents (taxChangeFromAttributes q))],
    [clause endTaxpayer False (.instruct "Adjust affected tax attributes.")],
    [clause endTaxpayer False (.instruct "Use corrected attributes for intervening years.")],
    [clause endTaxpayer False (.instruct "Carry adjusted attributes to subsequent years.")],
    [clause True False (.check (tier))],
    [clause tier False (.instruct "File the specified tracking report.")],
    [clause pass False (.instruct "Furnish prescribed statements further along the chain.")],
    [clause tier pass (.scaledCents (tierPayment q rates))],
    [clause tier False (.deadline (some q.auditedExtendedAdjustmentReturnDue))],
    [clause (tier ∧ q.tierElectedOut) False (.instruct "Tracking, payment or statement duties apply despite the tier's own election out.")],
    [clause tier False (.instruct "Use the partnership originally electing in the ownership chain.")],
    [clause (moved ∧ q.owner = .trust) False (.instruct "Apply implementing trust regulations.")],
    [clause moved False (.instruct "Determine penalties and additions under 6221. Reviewed-year partners bear them.")],
    [clause True False (.check (increase || pass))],
    [clause moved False (.instruct "Determine interest at the liable partner level.")],
    [clause increase False (.instruct "For each increase use the due date of its own affected return, including increases from attributes."),
     clause (increase ∧ differenceOnReturn q.affected>0) False (.deadline (some q.affected.due))],
    [clause moved False (.rateBps (q.shortTermRateBps+500))],
    [clause True False (.deadline (lastByDays q.noticeOfFinalAdjustment 90 q.applicableClosures))]]⟩
 | .requestAdjustment a =>
   let allowed := aarAllowed a
   let partner := sendToPartners a
   ⟨"US:6227",[
    [clause True False (.check (allowed))],
    [clause allowed False (.year a.fileYear)],
    [clause allowed partner (.scaledCents (imputedOnRequest a))],
    [clause (allowed ∧ partner) False (.instruct "Apply procedures similar to 6226 without the special interest rate."),
     clause (allowed ∧ partner) False (.rateBps (a.shortTermRateBps+300))],
    [clause (allowed ∧ imputedOnRequest a=0) False (.instruct "No entity payment route. Partners take the adjustment into account.")],
    [clause True False (.deadline (requestDeadline a))],
    [clause a.filed.valid False (.deadline (some a.filed))],
    [clause a.unextendedDue.valid False (.deadline (some a.unextendedDue))],
    [clause (afterNotice a) False (.instruct "AAR barred following notice of administrative proceeding.")],
    [clause True False (.instruct "Treasury guidance must coordinate section 905(c).")]]⟩

def correctionAfterNotice (notified : Bool) : AdministrativeChange :=
   ⟨true,⟨2026,2,20⟩,⟨2026,3,15⟩,⟨2027,3,10⟩,if notified then some ⟨2027,3,9⟩ else none,
    false,[],2027,[ordinaryLedger (-10000)],bba2025,false,false,400⟩

theorem aar_during_exam :
   aarAllowed (correctionAfterNotice false) ∧ sendToPartners (correctionAfterNotice false) ∧
     ¬aarAllowed (correctionAfterNotice true) := by decide +kernel


abbrev AdjustmentRequestOutcome := Judgments AuditOutcome
abbrev whoPaysAdjustmentRule := readPlan whoPaysPlan

theorem whoPaysAdjustment_cases (k : String) (x : AdjustmentRequest) (v : AdjustmentRequestOutcome) :
    resolve (whoPaysAdjustmentRule k) x=some v ↔ permits (whoPaysAdjustmentRule k) x v :=
  prescribed_effect (whoPaysAdjustmentRule k) x v
end TaxLaw.HouseholdCreditsLaw
