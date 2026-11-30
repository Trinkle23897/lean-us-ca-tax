import TaxLaw.LaterInclusionEvents
import TaxLaw.CompanyChecks

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- Current-year activity already reflects all other inversion consequences.
    The original §965(a) inclusion belongs to an earlier period. -/
structure CompanyPayingTransition where
  currentOperations : Corp.Corporation2025
  taxHistory : TaxOnPastProfits
  sameDomesticTaxpayerOtherInversionAndStateAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
structure CorporateTransitionDue where
  operations : CompanyTaxes
  creditProtectedRecapture : Nat
  priorTaxDueCents : Nat
  priorTaxLaterCents : Nat
  federalBeforeEstimatedPaymentsCents : Nat
  deriving Repr, ToJson, DecidableEq
def taxWithFinalInstallment (q : CompanyPayingTransition) : Option CorporateTransitionDue := do
  let z := q.taxHistory
  guard (q.sameDomesticTaxpayerOtherInversionAndStateAdjustmentsVerified && linked965 z &&
    !z.isREIT && !z.return6037SChannel && (z.current.account matches .original) &&
     z.current.unextendedTaxPeriodReviewed == 2025)
  let r ← transitionLiability z.current
  let standard ← (Corp.calculate q.currentOperations).toOption
  let d := (historicTaxAmounts z.historic).deduction
  let more := if z.inversion.any (fun t => recaptureTransition t 2025) then DRD.ratio 35 (100*d.den) d.num.toNat else 0
  let past := r.payableRegularCents+r.extraOnDemandCents
  return ⟨companyTaxLines standard,more,past,r.remainingCents,(standard.federal.netTax+more)*100+past⟩
def finalInstallmentRule (k : String) (q : CompanyPayingTransition) : Option (Resolution CorporateTransitionDue) :=
  if ["US:965","US:11","23151"].contains k then (taxWithFinalInstallment q).map (fun r => .onlyWhen true r r) else none
theorem finalInstallment_cases (k : String) (q : CompanyPayingTransition) (r : CorporateTransitionDue) :
    resolve (finalInstallmentRule k) q = some r ↔ permits (finalInstallmentRule k) q r :=
  prescribed_effect _ _ _
def finalCorporate965 (inverted : Bool) : CompanyPayingTransition :=
  let t := transitionWithStateFiling
  ⟨Cases.company,if inverted then t else {t with inversion := none},true⟩
def liabilityAfterInversion (inverted : Bool) :=
  (taxWithFinalInstallment (finalCorporate965 inverted)).map (fun r =>
    (r.operations.californiaTax,r.operations.federalTax,r.creditProtectedRecapture,r.priorTaxDueCents,
     r.federalBeforeEstimatedPaymentsCents))
set_option maxRecDepth 90000 in
theorem recapture_is_incremental_and_no_second_state_inclusion :
    liabilityAfterInversion false = some (8840,19144,0,266250,2180650) ∧
    liabilityAfterInversion true = some (8840,19144,19000,266250,4080650) :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
