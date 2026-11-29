import TaxLaw.OperatingTaxes
namespace TaxLaw.MembersLaw
open Lean
open California (Date)
open StateOwner

structure FinalRecord where
  kind : Form
  precedingFinalDesignatedAndCorrectForm : Bool
  noLaterReturnToReflectThisTaxRequired : Bool
  lastAuthorizedFilingDay : Date
  submittedFinal : Date
  didBusinessThereafter : Bool
  correctCertificateOrNotice : Bool
  filedWithSOS : Date
  anniversaryAndApplicablePostponementsChecked : Bool
  deriving Repr,ToJson,FromJson

def anniversary (q : FinalRecord) := ISO.afterMonths q.submittedFinal 12
def lastComplete (f : Form) (q : FinalRecord) :=
  q.kind == f && q.lastAuthorizedFilingDay.valid && q.submittedFinal.valid && q.filedWithSOS.valid &&
    (anniversary q).valid && q.anniversaryAndApplicablePostponementsChecked &&
    q.filedWithSOS.stamp != (anniversary q).stamp && q.filedWithSOS.stamp ≥ q.submittedFinal.stamp

def finalTax (f : Form) (q : FinalRecord) :=
  if lastComplete f q then
    some (q.precedingFinalDesignatedAndCorrectForm && q.noLaterReturnToReflectThisTaxRequired &&
      q.submittedFinal.stamp ≤ q.lastAuthorizedFilingDay.stamp &&
      !q.didBusinessThereafter && q.correctCertificateOrNotice && q.filedWithSOS.stamp < (anniversary q).stamp)
  else none

theorem wind_up (f : Form) (q : FinalRecord) (v : Bool) :
    finalTax f q = some v ↔ lastComplete f q ∧
    (v ↔ q.precedingFinalDesignatedAndCorrectForm ∧ q.noLaterReturnToReflectThisTaxRequired ∧
      q.submittedFinal.stamp ≤ q.lastAuthorizedFilingDay.stamp ∧ ¬q.didBusinessThereafter ∧
      q.correctCertificateOrNotice ∧ q.filedWithSOS.stamp < (anniversary q).stamp) := by
  cases v <;> simp [finalTax] <;> grind

structure Mail where
  received : Date
  authorizedDecreeOrCertificateFiled : Option Date
  byMail : Bool
  deriving Repr,ToJson,FromJson

def validLetter (m : Mail) :=
  m.received.valid && !m.authorizedDecreeOrCertificateFiled.any
    (fun d => !d.valid || d.stamp < m.received.stamp)

def closeMail (m : Mail) :=
  if validLetter m then some (m.authorizedDecreeOrCertificateFiled,California.Statute.plusDays 21 m.received,m.byMail)
  else none

theorem filing_and_acknowledgement (m : Mail) (v : Option Date × Date × Bool) :
    closeMail m = some v ↔ validLetter m ∧ v.1 = m.authorizedDecreeOrCertificateFiled ∧
    v.2.1 = California.Statute.plusDays 21 m.received ∧ v.2.2 = m.byMail := by
  rcases v with ⟨_,_,_⟩; unfold closeMail; grind

structure OldLP where
  stoppedBefore1997 : Bool
  filedFinalForYearEndingBefore1997 : Bool
  dissolutionUnder15623FiledBefore1997 : Bool
  periodAfterDissolution : Bool
  cancellation15623 : Option Date
  proposedDeficiencyOrTaxNoticeMailed : Option Date
  deriving Repr,ToJson,FromJson

def retroactive (q : OldLP) :=
  if q.cancellation15623.any (fun d => !d.valid) || q.proposedDeficiencyOrTaxNoticeMailed.any (fun d => !d.valid)
    then none else
    some (q.stoppedBefore1997 && q.filedFinalForYearEndingBefore1997 &&
       q.dissolutionUnder15623FiledBefore1997 && q.periodAfterDissolution &&
       q.cancellation15623.any (fun d => !q.proposedDeficiencyOrTaxNoticeMailed.any
        (fun n => n.stamp > 20010101 && civilDay d > civilDay n+60)))

theorem old_notice (q : OldLP) (v : Bool) :
    retroactive q = some v ↔
    (∀ c, q.cancellation15623 = some c → c.valid) ∧
    (∀ d, q.proposedDeficiencyOrTaxNoticeMailed = some d → d.valid) ∧
    (v ↔ q.periodAfterDissolution ∧ q.stoppedBefore1997 ∧ q.filedFinalForYearEndingBefore1997 ∧
       q.dissolutionUnder15623FiledBefore1997 ∧ ∃ d, q.cancellation15623=some d ∧
       ∀ n, q.proposedDeficiencyOrTaxNoticeMailed=some n → n.stamp>20010101 → civilDay d≤civilDay n+60) := by
  unfold retroactive
  cases q.cancellation15623 <;> cases q.proposedDeficiencyOrTaxNoticeMailed <;> simp <;> grind

def closingCase (f : Form) (d : Nat) : FinalRecord :=
  ⟨f,true,true,⟨2025,9,15⟩,⟨2025,4,17⟩,false,true,⟨2026,4,d⟩,true⟩
def oldNoticeCase (d : Nat) : OldLP :=
  ⟨true,true,true,true,some ⟨2025,3,d⟩,some ⟨2025,1,1⟩⟩
end TaxLaw.MembersLaw
