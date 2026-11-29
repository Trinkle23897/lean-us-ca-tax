import TaxLaw.PriorityWorksheet
import TaxLaw.PteConsent
namespace TaxLaw.Priority
open Lean
open Quoted

open PteLedger PassThrough StateOwner

-- §19914(b) preserves the ability to elect despite a default;
-- it does not cancel the deadline, the unpaid amount or the §17052.11 haircut.
theorem pay_short (e : EntityElection) (eligible : entityEligible e)
    (filed : e.timelyOriginalElection) (missed : shortCents true e > 0) :
    interpret fte (some true) (given fteAt .conflictOnPoint true) = found .currentControlsOnConflict ∧
    (outcome false true e).bindingElection = false ∧ (outcome true true e).bindingElection ∧
    (outcome true true e).byOwner = e.members.map (credit (shortCents true e) (netAmount e)) ∧
    (outcome true true e).originalDueBalance = amount (netAmount e)-e.firstPaidByApplicableJuneDeadline := by
  refine ⟨choose fteAt .despite true "subdivision (a)" true (by decide),?_⟩
  obtain ⟨yes,no⟩ := shortfall e eligible filed missed
  simp [outcome,yes,no]

private theorem next_year (q : Annual) (r : Summary) (ok : annual q = .ok r)
    (ends : q.period.first.year = lastYear q.laterPart) (fiscal : q.crossYear18566) :
    r.shareYearIfQualified = q.period.first.year+1 := by
  rw [(bridge _ _ ok ends).1]
  simp [recipientYear,ends,fiscal]

theorem terminal_old (q : Annual) (r : Summary) (ok : annual q = .ok r)
    (_binds : r.result.bindingElection)
    (part : q.laterPart = false) (y : q.period.first.year = 2025) (fiscal : q.crossYear18566) :
    interpret awardOld (some true) (given awardOldAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧ r.shareYearIfQualified = 2026 := by
  refine ⟨choose awardOldAt .despite true "subdivision (a)" true (by decide),?_⟩
  simpa [y] using next_year q r ok (by simp [part,y,lastYear]) fiscal

theorem terminal_new (q : Annual) (r : Summary) (ok : annual q = .ok r)
    (_binds : r.result.bindingElection)
    (part : q.laterPart) (y : q.period.first.year = 2030) (fiscal : q.crossYear18566) :
    interpret awardNew (some true) (given awardNewAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧ r.shareYearIfQualified = 2031 := by
  refine ⟨choose awardNewAt .despite true "subdivision (a)" true (by decide),?_⟩
  simpa [y] using next_year q r ok (by simp [part,y,lastYear]) fiscal

-- An included statutory taxpayer is not necessarily a qualified owner.
theorem partnered_exception (q : Holder) (h : q.partnershipOwner) (net : Int) (pay : Nat) :
    interpret pitTaxpayer (some true) (given pitTaxpayerAt .satisfiesCitedDescription true) =
      found (.meetsCitedCriterion true) ∧
    qualifies {q with caPersonalTaxpayer17004 := true} = false ∧
    amountIncluded {q with caPersonalTaxpayer17004 := true} net pay = 0 := by
  refine ⟨choose pitTaxpayerAt .definedBy false "Section 17004" true (by decide),?_⟩
  simp [qualifies,exemption,entrant,PteLedger.named,h,amountIncluded]

theorem electing_share (q : Holder) (net : Int) (pay : Nat) :
    let yes := qualifies q
    interpret definedOwner (some true) (given definedOwnerAt .satisfiesCitedDescription yes) =
      found (.meetsCitedCriterion yes) ∧
    interpret definedOwnerNew (some true) (given definedOwnerNewAt .satisfiesCitedDescription yes) =
      found (.meetsCitedCriterion yes) ∧
    (amountIncluded q net pay > 0 ↔ yes ∧ net+pay > 0) := by
  refine ⟨choose definedOwnerAt .definedBy false "Section 17052.10" _ (by decide),
    choose definedOwnerNewAt .definedBy false "Section 17052.11" _ (by decide),?_⟩
  simp [amountIncluded]; grind
end TaxLaw.Priority
