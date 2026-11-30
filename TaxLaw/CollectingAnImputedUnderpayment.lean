import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnershipDebtCollection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
inductive Recovery where
 | collection6232 (caseFile : CollectionPhase)
 | interest6233 (period : ImputedInterest)
 deriving Repr,ToJson,FromJson

inductive RecoveryFinding where
 | check (result : Bool)
 | instruct (direction : String)
 | deadline (day : Option Date)
 | interestInterval (first last : Date) (interveningAdjustmentCents : Int)
 | amounts (partnerNumerators : List Nat) (denominator : Nat)
 | cents (amount : Nat)
 | base10000thCent (amount : Nat)
 | rateBps (points : Nat)
 | needFacts
 deriving Repr,DecidableEq,ToJson

def recoveryPlan : Recovery → Plan RecoveryFinding
 | .collection6232 x =>
    let regular := !bypass6232b x
    let permit := assessmentAllowed x
    let sanction := delinquentImputation x
    let collect := chargeOwners x
    ⟨"US:6232",[
    [clause permit False (.instruct "Assess and collect like adjustment-year subtitle A tax.")],
    [clause True False (.instruct "Chapter 63 subchapter B excluded.")],
    [clause (x.obligation = .aar) False (.instruct "Pay when the AAR is filed. Assessment may begin then.")],
    [clause True False (.check (permit)),
     clause (regular ∧ ¬permit) False (.instruct "No assessment, levy or judicial collection until restrictions expire.")],
    [clause regular False (.deadline (lastRestricted x))],
    [clause (regular ∧ x.suitPending) False (.instruct "Await final decision.")],
    [clause (similarAmount x) False (.instruct "Specified similar amount is excepted from the waiting period.")],
    [clause (regular ∧ ¬permit ∧ x.actionAttempted) False (.instruct "Proper court may enjoin despite section 7421(a)."),
     clause True False (.check (regular && !permit && x.actionAttempted && x.timelySuitOnTheseAdjustments))],
    [clause x.mathOrClerical x.tier6222Inconsistency (.instruct "Use 6213(b)(1) and (2) for a notified mathematical or clerical error.")],
    [clause x.tier6222Inconsistency False (.instruct "Treat as mathematical or clerical, without 6213(b)(2).")],
    [clause True False (.instruct "A signed written waiver filed with IRS can waive subsection (b) at any time, even before notice.")],
    [clause (x.obligation = .imputed ∧ ¬x.timelySuitBrought ∧ (lastRestricted x).any (·.stamp<x.actionOn.stamp)) False (.cents x.finalNoticeLiabilityCents)],
    [clause True False (.check (sanction))],
    [clause sanction False (.rateBps (x.shortTermBps+500))],
    [clause collect False (.amounts (netShares x) x.shareDenominator),
     clause collect False (.instruct "IRS may assess adjustment-year closing partners or 6241(7) former partners.")],
    [clause True False (.check (similarAmount x))],
    [clause True False (.check (x.obligation == .tierKeepingPayment))],
    [clause True False (.check (x.obligation == .assessedPartnershipPartner))],
    [clause True False (.check (fullShares x && validReconciliation x)),
     clause (sanction ∧ (¬fullShares x ∨ ¬validReconciliation x)) False .needFacts],
    [clause sanction False (.cents (remainingImputation x)),
     clause sanction False (.instruct "Credit each partner payment. Bar new partner assessment for amounts paid by the partnership.")],
    [clause True False (.instruct "Treat S corporations and shareholders as partnerships and partners.")],
    [clause collect False (.instruct "Exclude subchapter B deficiency procedures.")],
    [clause sanction x.laterAssessmentException (.deadline (ownerCollectionEnd x))]]⟩
 | .interest6233 p =>
    let valid := validAccrual p
    let base := reviewImputed p.year
    let applies := valid && !p.year.effective6226
    let overdue := applies && base>0 && pastPayment p
    ⟨"US:6233",[
    [clause True False (.check (applies)),
     clause (¬valid) False .needFacts],
    [clause applies False (.instruct "Compute reviewed-year interest under chapter 67.")],
    [clause applies False (.instruct "Partnership bears applicable additions, penalties and additional amounts.")],
    [clause (applies ∧ p.reviewedDue.stamp<(endAccrual p).stamp) False (.interestInterval (California.Statute.plusDays 1 p.reviewedDue) (endAccrual p) p.dueInterveningAdjustmentCents)],
    [clause applies False (.base10000thCent base),
     clause applies False (.instruct "Treat partnership as chapter 1 individual and imputed shortfall as actual reviewed-year underpayment or understatement.")],
    [clause True False (.check (overdue))],
    [clause overdue False (.instruct "Partnership bears late payment interest.")],
    [clause overdue False (.instruct "Partnership bears late payment penalties.")],
    [clause overdue False (.instruct "Use adjustment-year underpayment for interest.")],
    [clause overdue False (.base10000thCent base)],
    [clause overdue False (.instruct "Apply 6651(a)(2).")],
    [clause overdue False (.instruct "Use the imputed amount as underpayment for chapter 68 subchapter A part II.")],
    [clause p.subjectToDeposit6603 False (.instruct "Apply section 6603 deposit suspension.")]]⟩

def paidBeforeYearEnd : ImputedInterest :=
  ⟨shiftedProfit 270,⟨2026,3,15⟩,⟨2028,3,15⟩,⟨2027,12,15⟩,some ⟨2027,12,1⟩,⟨2028,4,30⟩,0,false⟩

theorem payment_cuts_off_early :
   endAccrual paidBeforeYearEnd=⟨2027,12,1⟩ ∧ ¬pastPayment paidBeforeYearEnd := by decide +kernel

def onePartnerSettled := {collectTiers 12 with paidByEachPartnerCents:=[30000,0]}
theorem paid_share_retired :
    chargeOwners onePartnerSettled ∧ netShares onePartnerSettled=[0,3*60000] := by decide +kernel


abbrev RecoveryOutcome := Judgments RecoveryFinding
abbrev imputedRecoveryRule := readPlan recoveryPlan

theorem imputedRecovery_cases (k : String) (x : Recovery) (v : RecoveryOutcome) :
    resolve (imputedRecoveryRule k) x=some v ↔ permits (imputedRecoveryRule k) x v :=
  prescribed_effect (imputedRecoveryRule k) x v
end TaxLaw.HouseholdCreditsLaw
