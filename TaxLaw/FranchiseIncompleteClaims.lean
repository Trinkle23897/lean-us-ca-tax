import TaxLaw.PublicTaxWarrants
import TaxLaw.InformalRefund
import TaxLaw.PreservingSalesClaims

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

-- Member pairs are written authorization and signature by the member
-- or authorized representative. An individual FTB claim also needs a signature.
structure RefundForm where
  written : Bool
  specificGrounds : Bool
  individualSignature : Bool
  members : Option (List (Bool × Bool))
  deriving Repr,ToJson,FromJson
def salesForm (q : RefundForm) : Procedure.ClassClaim :=
  ⟨q.written && q.specificGrounds,q.members.isSome,q.members.getD []⟩
def authorizations (q : RefundForm) :=
  q.members.any fun members => !members.isEmpty && members.all Prod.fst
def claimantSignatures (q : RefundForm) :=
  match q.members with
  | none => q.individualSignature
  | some members => !members.isEmpty && members.all Prod.snd
def refundFormValid (src : String) (q : RefundForm) :=
  if src == "19322" then ReleaseRefund.written
     ⟨q.written,claimantSignatures q,q.specificGrounds,q.members.isSome,authorizations q⟩
  else if src == "6904" then Procedure.validClass (salesForm q)
  else q.written && q.specificGrounds
def refundFormRows (src : String) (q : RefundForm) : Plan Effect :=
  let ftb := src == "19322"
  let forClass := q.members.isSome
  let first := [
    clause (refundFormValid src q) False (Effect.instruction "Meets the listed form requirements for this claim."),
    clause (!q.written || !q.specificGrounds) False (.instruction "Submit a written claim stating specific grounds."),
    clause (ftb && !forClass && !q.individualSignature) False (.instruction "The taxpayer or authorized representative must sign.")]
  let each := [
    directRow (forClass && !authorizations q) "Attach written authorization of every class member.",
    directRow (forClass && !claimantSignatures q) "Obtain each taxpayer's signature or authorized representative's signature.",
    directRow (forClass && !q.specificGrounds) "State specific grounds for the class claim."]
  let rows := if ftb then [first] ++ each else if src == "6904" then
     [first,directRow forClass "Apply all class claim requirements."] ++ each else [first]
  ⟨src,rows⟩
def completeForm : RefundForm := ⟨true,true,true,none⟩
theorem individual_signature :
    let f := {completeForm with individualSignature := false}
    refundFormValid "6904" f ∧ refundFormValid "19322" f = false ∧
    refundFormValid "6904" {f with members := some [(true,true),(true,false)]} = false :=
  by decide +kernel

structure RefundPayment where
  posted : Date
  cents : Nat
  deriving Repr,ToJson,FromJson
structure UnpaidIncomeTax where
  form : RefundForm
  filed : Date
  taxAssessedOrAssertedCents : Nat
  -- Applied to this tax only. Order on the claim date matters.
  paidBeforeClaim : List RefundPayment
  paidAfterClaim : List RefundPayment
  deriving Repr,ToJson,FromJson
def outstandingAtClaim (q : UnpaidIncomeTax) :=
  q.taxAssessedOrAssertedCents - (q.paidBeforeClaim.map RefundPayment.cents).sum
def incomePartial (q : UnpaidIncomeTax) :=
  q.filed.valid && q.filed.stamp ≥ 20020101 && refundFormValid "19322" q.form &&
    outstandingAtClaim q > 0 && q.paidBeforeClaim.all (fun p => p.posted.valid && p.posted.stamp ≤ q.filed.stamp)
def fullPaymentOn (owed : Nat) : List RefundPayment → Option Date
  | [] => none
  | p :: more => if p.cents ≥ owed then some p.posted else fullPaymentOn (owed-p.cents) more
-- Keep the short payment history chronologically ordered with a
-- structural recursion so the kernel can replay an unsorted ledger.
def insertPayment (p : RefundPayment) : List RefundPayment → List RefundPayment
  | [] => [p]
  | q :: more => if p.posted.stamp ≤ q.posted.stamp then p :: q :: more else q :: insertPayment p more
def completeTaxPayment (q : UnpaidIncomeTax) : Option Date := do
  guard (incomePartial q && q.paidAfterClaim.all (fun p => p.posted.valid && q.filed.stamp ≤ p.posted.stamp))
  let payments := q.paidAfterClaim.foldr insertPayment []
  fullPaymentOn (outstandingAtClaim q) payments
def excludedBySevenYears (q : UnpaidIncomeTax) (full : Date) :=
  let old := (q.paidBeforeClaim ++ q.paidAfterClaim).filter fun p =>
    p.posted.stamp < (Remedy.back full 84).stamp
  (old.map RefundPayment.cents).sum
def incompleteClaimRows (src : String) (q : UnpaidIncomeTax) : Plan Effect :=
  let partialClaim := incomePartial q
  let full := completeTaxPayment q
  let validLater := q.paidAfterClaim.all fun p => p.posted.valid && q.filed.stamp ≤ p.posted.stamp
  ⟨src,[
    [clause partialClaim False (.instruction "Treat this initial filing as a claim solely for tolling the §19306 periods."),
     clause (partialClaim && !validLater) False (.review "Verify dates and allocation of later payments."),
     clause (partialClaim && validLater && full.isNone) False (.instruction "Await full payment for other purposes."),
     clause full.isSome False (.instruction "Deemed filing date for all other purposes, including §§19323–19324, 19331, 19335, 19384–19385."),
     clause full.isSome False (.deadline (full.getD q.filed)),
     clause full.isSome False (.instruction "Exclude these payments more than seven years before the full payment date from credit or refund."),
     clause full.isSome False (.cents (excludedBySevenYears q (full.getD q.filed)))],
    directRow (q.filed.valid && q.filed.stamp ≥ 20020101) "Apply without regard to taxable year."]⟩
def payingThrough (day : Nat) : UnpaidIncomeTax :=
  ⟨completeForm,⟨2019,7,11⟩,12000,[⟨⟨2018,6,3⟩,2500⟩],
     [⟨⟨2025,6,day⟩,500⟩,⟨⟨2024,12,1⟩,9000⟩]⟩
theorem exact_seven_year_cutoff :
    completeTaxPayment (payingThrough 3) = some ⟨2025,6,3⟩ ∧
    excludedBySevenYears (payingThrough 3) ⟨2025,6,3⟩ = 0 ∧
    excludedBySevenYears (payingThrough 4) ⟨2025,6,4⟩ = 2500 ∧
    completeTaxPayment {(payingThrough 3) with taxAssessedOrAssertedCents := 12001} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
