import TaxLaw.PteText
namespace TaxLaw.PteLedger
open Lean
open Quoted
open PassThrough StateOwner

def atMember (e : EntityElection) (front : List Share) (m : Share) (tail : List Share)
    (consent : Bool) := {e with members := front ++ {m with consent} :: tail}

theorem no_veto (e : EntityElection) (a b : List Share) (m : Share) (newer first : Bool) :
    let yes := atMember e a m b true
    let no := atMember e a m b false
    allowed newer first yes = allowed newer first no ∧
    netAmount yes = netAmount no+consentingAmount {m with consent := true} := by
  have h (l : Share) : (a ++ l :: b).isEmpty = false := by cases a <;> rfl
  have n : consentingAmount {m with consent := false} = 0 := nonconsent _ rfl
  simp [allowed,entityEligible,shortCents,requiredCents,atMember,netAmount,h,n,List.all_append]
  omega

theorem not_instead (q : Annual) (r : Summary) (h : annual q = .ok r) :
    r.procedure.amountWithOtherTaxOrFee =
      q.otherTaxAndFees + (if r.result.bindingElection then amount (netAmount q.facts) else 0) ∧
    r.result.originalDueBalance + q.facts.firstPaidByApplicableJuneDeadline =
      r.result.additionalTax + r.result.excessOrUnapplied := by
  rw [(covered_filing _ _ h).2.2]
  simp only [annually,administration,outcome]
  by_cases g : allowed q.laterPart (firstDue q.period) q.facts <;> simp [amount,g] <;> omega
end TaxLaw.PteLedger
