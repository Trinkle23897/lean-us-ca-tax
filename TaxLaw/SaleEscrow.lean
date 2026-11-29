import TaxLaw.RealtyHolding
namespace TaxLaw.Withheld
open SourceReading Lean

structure Escrow where
  citizenOrForeignFactsAndSingleCashTransferVerified : Bool
  sale : InterestSale
  california : Property
  reliedInGoodFaithOnUntrueSignedExemption : Bool
  transferorKnowinglyFalseToAvoidWithholding : Bool
  transfereeOmittedPayment : Bool
  reasonableCauseFailureWithholding : Bool
  reasonableCauseNoticeFailure : Bool
  transferorTimelyPaidActualTax : Bool
  deriving Repr, ToJson, FromJson
structure Contract where
  buyerResidenceWithinFederalRule : Bool
  usCents : Nat
  perStatuteIfStandardCents : Nat
  perFormIfStandardCents : Nat
  caCents : Nat
  requiredCents : Nat
  buyerLiabilityCAIfFailureCents : Nat
  escrowNoticeExposureCents : Nat
  sellerExposureCents : Nat
  deriving DecidableEq, Repr, ToJson
def fine (amountCents : Nat) := max 50000 ((amountCents+5)/10)
def charges (v : Escrow) (base : Nat) : Contract :=
  let p := v.california
  let required := subject593 p
  let safe := v.reliedInGoodFaithOnUntrueSignedExemption
  let notified := p.notifiedInWriting || p.facilitator
  let us := due1445 v.sale
  let ca := if required && notified && !safe then base else 0
  let penalty := if required then fine base else 0
  ⟨residence v.sale.home,us,if required then saleFraction p.fullPrice else 0,
   if required then cents p.fullPrice 333 else 0,ca,us+ca,
   if !safe && p.notifiedInWriting && v.transfereeOmittedPayment && !v.reasonableCauseFailureWithholding
     then penalty else 0,
   if !safe && !notified && !v.reasonableCauseNoticeFailure && !v.transferorTimelyPaidActualTax then penalty else 0,
   if v.transferorKnowinglyFalseToAvoidWithholding then 2*penalty else 0⟩
def escrowFailure : Article "CA:18668" :=
  ⟨direct (fun v => subject593 v.california && (select593 v.california).isSome)
     (fun v => (select593 v.california).map (charges v))⟩
theorem reliance_protects_others (p : Escrow) (a : Nat)
    (yes : p.reliedInGoodFaithOnUntrueSignedExemption) :
    (charges p a).buyerLiabilityCAIfFailureCents = 0 ∧
    (charges p a).escrowNoticeExposureCents = 0 := by simp [charges,yes]
def atClosing (q : Escrow) : Except String Contract := do
  if !q.citizenOrForeignFactsAndSingleCashTransferVerified || !defensible q.sale.home ||
     (q.california.signedValidSellerExemption &&
      (q.reliedInGoodFaithOnUntrueSignedExemption || q.transferorKnowinglyFalseToAvoidWithholding)) then
    throw "Verify one outright 2025 sale, transferor, reliable exemption and nonforeign certificates, family occupancy, state price, written notices and recognized gain. Exclude exchanges, partnerships with additional withholding and special rulings."
  let some base := select593 q.california
    | throw "Certified alternative is below the required rate on recognized state gain."
  return charges q base
def transferHome (price : Nat) (family := true) (statute := false) : Escrow :=
  ⟨true,⟨true,false,none,price,⟨90,180,135,270,family⟩⟩,
   ⟨price,true,.individual,false,false,false,true,false,if statute then .statutoryThird else .formDecimal⟩,
    false,false,false,false,false,false⟩
def transferGain : Escrow :=
  let t := transferHome 1200000
  {t with california := {t.california with method := .alternative 50000 615000}}
def lacksNotice (paid : Bool) : Escrow :=
  let s := transferHome 300000
  {s with california := {s.california with notifiedInWriting := false}, transferorTimelyPaidActualTax := paid}
theorem compare_methods :
    saleFraction 1200000-cents 1200000 333 = 4000 ∧
    select593 transferGain.california = some 615000 := by decide +kernel
end TaxLaw.Withheld
