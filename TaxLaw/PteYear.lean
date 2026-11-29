import TaxLaw.PteAuthority
namespace TaxLaw.PteLedger
open Lean
open Quoted
open California (Date)
open AccountingYear (Interval)
open PassThrough

structure Annual where
  period : Interval
  calendarOwnerAndOrdinaryPeriodIncludingAnyShortOrFiscalConfirmed : Bool
  correspondingOwnerYearConfirmed : Bool
  crossYear18566 : Bool
  laterPart : Bool
  extended164 : Bool
  actualRepeal164 : Option Date
  federalVersionAndChangesChecked : Bool
  taxClassAndMembersConfirmed : Bool
  timelyAmountsAndFTBProcedureChecked : Bool
  facts : EntityElection
  otherTaxAndFees : Nat
  contextRequiresDifferentDefinitions : Bool
  deriving FromJson,ToJson,Repr

def periodOK (q : Annual) :=
  let p := q.period
  p.first.valid && p.last.valid && p.first.stamp ≤ p.last.stamp &&
    p.first.year ≤ p.last.year && p.last.year ≤ p.first.year+1 &&
    p.last.stamp < p.first.stamp+10000 &&
    (q.crossYear18566 == (p.first.year != p.last.year)) &&
    q.calendarOwnerAndOrdinaryPeriodIncludingAnyShortOrFiscalConfirmed && q.correspondingOwnerYearConfirmed

def operative (q : Annual) :=
  active q.laterPart q.period.first.year q.extended164 q.actualRepeal164

def confirmed (q : Annual) :=
  periodOK q && q.federalVersionAndChangesChecked && !q.actualRepeal164.any (fun d => !d.valid) &&
    q.taxClassAndMembersConfirmed && q.timelyAmountsAndFTBProcedureChecked &&
    !q.facts.members.isEmpty && q.facts.members.length ≤ 200

structure Summary where
  prepaymentRequired : Bool
  shareYearIfQualified : Nat
  partRepealDateUnderSuppliedLaw : Date
  creditSectionRepealDate : Date
  result : StateOwner.Computation
  procedure : Administration
  deriving ToJson,Repr

def annually (q : Annual) : Summary :=
  let first := firstDue q.period
  let result := StateOwner.outcome q.laterPart first q.facts
  ⟨first,q.period.last.year,partRepeal q.laterPart q.actualRepeal164,creditRepeal q.laterPart,
   result,administration q.laterPart q.contextRequiresDifferentDefinitions result q.otherTaxAndFees⟩

def annual (q : Annual) : Except String Summary :=
  if !confirmed q then .error "Review taxable period, shareholder year, enacted law, qualification or payments"
  else if !operative q then .error "Entity year outside this statutory regime"
  else if (annually q).result.byOwner.any (fun c => c.computedReduction > c.grossCredit) then
    .error "Reduction exceeds the award, check reporting"
  else .ok (annually q)

theorem covered_filing (q : Annual) (r : Summary) (ok : annual q = .ok r) :
    confirmed q ∧ operative q ∧ r = annually q := by
  unfold annual at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp_all

theorem bridge (q : Annual) (r : Summary) (ok : annual q = .ok r)
    (finalYear : q.period.first.year = StateOwner.lastYear q.laterPart) :
    r.shareYearIfQualified = StateOwner.recipientYear q.laterPart q.crossYear18566 q.period.first.year ∧
    r.creditSectionRepealDate.year = q.period.first.year+2 := by
  obtain ⟨g,_,rfl⟩ := covered_filing _ _ ok
  simp only [confirmed,periodOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  simp only [annually,StateOwner.recipientYear,creditRepeal,finalYear,beq_self_eq_true,Bool.and_true]
  grind

theorem original_required (q : Annual) (r : Summary) (h : annual q = .ok r) :
    r.procedure.bindEachMemberIrrevocablyForYear ↔ entityEligible q.facts ∧
    q.facts.timelyOriginalElection ∧
      (q.laterPart ∨ ¬firstDue q.period ∨ 100*q.facts.firstPaidByApplicableJuneDeadline ≥ required q.facts.previousTax) := by
  rw [(covered_filing _ _ h).2.2]
  simp only [annually,administration,StateOwner.outcome,StateOwner.allowed,StateOwner.requiredCents,
    StateOwner.shortCents,required,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  grind
end TaxLaw.PteLedger
