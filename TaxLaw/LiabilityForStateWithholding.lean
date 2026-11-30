import TaxLaw.WithholdingOnLandPayments
import TaxLaw.InterestOnTax

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Withheld

structure HeldForState where
  requiredCents : Nat
  withheldCents : Nat
  timelyPaidCents : Nat
  taxpayerTaxDueCents : Nat
  reasonableCauseProven : Bool
  balanceDueDate : California.Date
  allRemainingPaid : California.Date
  ordinaryRateAndSingleLatePayment : Bool
  deriving Repr,ToJson,FromJson

def generalFailureCap (q : HeldForState) :=
  min q.requiredCents (max q.withheldCents q.taxpayerTaxDueCents)

def balanceOnFailure (q : HeldForState) :=
  if q.reasonableCauseProven then 0 else generalFailureCap q - q.timelyPaidCents

theorem failure_below_required (q : HeldForState) :
    balanceOnFailure q ≤ q.requiredCents - q.timelyPaidCents := by
  unfold balanceOnFailure generalFailureCap
  split <;> omega

def interestOnHeld (q : HeldForState) : Option Nat :=
  let d := q.balanceDueDate
  let p := q.allRemainingPaid
  if !q.ordinaryRateAndSingleLatePayment || !Reciprocal.interval d p then none
  else some (Reciprocal.interestCents (q.requiredCents - q.timelyPaidCents)
    (Reciprocal.splitRate (Home.ordinal d) (Home.ordinal p) (Home.ordinal ⟨2025,7,1⟩)))

/-- Notice and false-statement exposures use the liability *without* a false statement.
    The generic agent's balance is used only for its own breach. -/
structure WithholdingFailure where
  payment : HeldForState
  closing : Option Escrow
  noticeGround : SellerStatement
  proceedsDirectedToIntermediary : Bool
  deriving Repr,ToJson,FromJson

def nonpayment18668 (v : WithholdingFailure) : List EstimateLine :=
  let q := v.payment
  let x := v.closing.getD (transferHome 0)
  let p := x.california
  let receipt := v.closing.bind fun c => (atClosing c).toOption
  let valid := receipt.any (fun c => c.caCents==q.requiredCents)
  let known := v.closing.isNone || valid
  let c := receipt.getD (charges x 0)
  let a := known && q.requiredCents>0
  let balance := a && q.timelyPaidCents < q.requiredCents
  let short := a && q.withheldCents < q.requiredCents
  let unremitted := balance && q.timelyPaidCents < q.withheldCents
  let partialSale := short && unremitted && v.closing.isSome
  let ordinary := (short && v.closing.isNone) || (unremitted && !partialSale)
  let liability := balanceOnFailure q
  let interest := interestOnHeld q
  let subject := valid && subject593 p
  let price := (select593 p).getD 0
  let notice := valid && p.californiaInterest && !p.facilitator
  let writing := p.signedValidSellerExemption || x.reliedInGoodFaithOnUntrueSignedExemption
  let residentEntity := (corporateSeller p.transferor || p.transferor==.partnership) && p.organizedQualifiedOrStaffedInCAAfter
  let cert := fun k => notice && writing && v.noticeGround == k
  [taxLine a "Required withholding treated as agent's tax" ++
     installmentLine (ordinary && !q.reasonableCauseProven) liability ++
     missingEstimate (!known || partialSale) "Reconcile sale evidence or both failures on a partly withheld sale",
   installmentLine (balance && interest.isSome) (interest.getD 0) ++
     missingEstimate (balance && interest.isNone) "Resolve section 19521 rates and payment dates",
   installmentLine (q.withheldCents>0) q.withheldCents ++ taxLine (q.withheldCents>0) "Special fund in trust",
   installmentLine (subject && short && x.transfereeOmittedPayment) c.buyerLiabilityCAIfFailureCents,
   installmentLine subject 50000,installmentLine subject ((price+5)/10),
   installmentLine (subject && !p.notifiedInWriting && !p.facilitator) c.escrowNoticeExposureCents,
   taxLine notice "Serve prescribed written notice",taxLine notice "Explain fraction of price or certified election",
   taxLine (notice && (p.transferor==.individual || p.transferor==.trust || v.proceedsDirectedToIntermediary))
     "Individual, estate or trust, or intermediary proceeds",
   taxLine (notice && p.transferor != .individual && p.transferor != .trust && !residentEntity) "Entity lacks permanent place",
   installmentLine (notice && subject) (fine price),
   taxLine (notice && (p.fullPrice≤100000 || writing || residentEntity)) "Describe applicable exception",
   taxLine (notice && p.fullPrice≤100000) "Price exception",taxLine (notice && residentEntity) "Local entity certificate",
   taxLine (notice && writing && !residentEntity) "Perjury certificate",
   taxLine (cert .residence) "Residence",taxLine (cert .lastUse) "Last use as residence",
   taxLine (cert .exchange) "Exchange to extent unrecognized",
   taxLine (cert .conversion) "Involuntary conversion and replacement intent",
   taxLine (cert .lossOrNonrecognition) "Loss or gain outside recognition",
   taxLine notice "Warn of fraudulent certificate sanction",
   taxLine (valid && x.transferorTimelyPaidActualTax) "Escrow person relieved",
   taxLine (valid && x.reliedInGoodFaithOnUntrueSignedExemption) "Protect buyer and escrow",
   installmentLine (subject && x.transferorKnowinglyFalseToAvoidWithholding) c.sellerExposureCents,
   taxLine (a || subject) "Assess and collect on notice and demand outside article 3"]

def foreignPartner18666 (x : Participation) : List EstimateLine :=
  let isSale := match x.taxable with | .transfer _ => true | _ => false
  let corp := x.kind != .individual
  let a := x.nonpublicForeignPartnerNoUnresolvedExemptionOrDebtLimits
  let extra := !x.stateRate17043DoesNotApply
  let unknown := !isSale && !corp && extra
  let payment := holding x.kind x.taxable extra
  let rate := partnerRate x.kind extra
  [installmentLine (a && !unknown) payment.californiaRequiredCents ++
     missingEstimate (!a || unknown) "Verify CA source, certificates and application of sections 17043 and 18666",
   [clause (a && !isSale && !corp) False (.rate rate 10000)],
   [clause (a && !isSale && corp) False (.rate rate 10000)],
   taxLine (a && isSale) "No adoption of disposition withholding under 1446(f)" ++
     installmentLine (a && isSale) payment.usRequiredCents]

def realtyShortfall : WithholdingFailure :=
  ⟨⟨615000,0,0,200000,false,⟨2025,6,20⟩,⟨2025,7,10⟩,true⟩,
   some {transferGain with transfereeOmittedPayment := true},.noClaim,false⟩

theorem two_withholding_failures :
    balanceOnFailure realtyShortfall.payment = 200000 ∧
    (realtyShortfall.closing.bind (fun q => (atClosing q).toOption)).map
      (·.buyerLiabilityCAIfFailureCents) = some 61500 := by decide

end TaxLaw.IncomeDeductionsLaw
