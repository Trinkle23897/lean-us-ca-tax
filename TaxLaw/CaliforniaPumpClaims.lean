import TaxLaw.MarketEntries
import TaxLaw.DieselVendor
import TaxLaw.ReturnExcess
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace ClaimedFuelPurpose
deriving instance Repr, ToJson, FromJson for ExciseReimbursement.Purpose
end ClaimedFuelPurpose

/-- Numbers refer to the corresponding uses in §§8101 and 60501 separately. -/
def fuelUseLine (diesel insideBulk creditCard : Bool) : ExciseReimbursement.Purpose → Nat
  | .offHighway _ => if diesel then 6 else 1
  | .exportOutside .. => if diesel then 7 else 2
  | .government _ => if diesel then (if creditCard then 16 else 15) else 3
  | .constructionSite _ => if diesel then 8 else 4
  | .consular _ => if diesel then 13 else 5
  | .repeated _ => if diesel then 18 else (if insideBulk then 7 else 6)
  | .taxableBlendAfter2011 => if diesel then 0 else 8
  | .forest .. => if diesel then 9 else 0
  | .usReservationQualifyingPortion => if diesel then 10 else 0
  | .ordinaryLoss => if diesel then 14 else 0
  | .trainOperatorWithExemption => if diesel then 17 else 0
  | .neither => 0

structure PumpClaimFacts where
  diesel : Bool := false
  purpose : ExciseReimbursement.Purpose := .neither
  paidMills : Nat := 0
  quarter : Nat := 0
  gallons : Nat := 0
  claimantEligible : Bool := false
  completeTimelyUniqueEvidenceAndClaim : Bool := false
  forExemptBusOrFarming : Bool := false
  useOrExport : Bool := false
  receiptDate : Option California.Date := none
  bought : Option California.Date := none
  repeatedInsideBulk : Bool := false
  supplierCreditCard : Bool := false
  taxedSameSupplierBioPortionBeforeUntaxedDyedBlend : Bool := false
  sellerAndBuyerAttestNoVisibleDye : Bool := false
  earlierQualifyingUnclaimedMillsThisYear : Nat := 0
  vendor : Option ExciseReimbursement.Vendor := none
  work : Option ExciseReimbursement.WorkFuel := none
  deriving Repr, FromJson, ToJson

structure PumpCredits where
  purposeLine : Nat
  refundMills : Nat
  quarterly : Bool
  anyDay : Bool
  vendor : Option ExciseReimbursement.Entitlement
  gasPaidBy : Option California.Date
  vendorPaidBy : Option California.Date
  work : Option ExciseReimbursement.BothFuels
  deriving Repr, DecidableEq, ToJson

def repaidFuel (x : PumpClaimFacts) : PumpCredits :=
  let d := x.diesel
  let bio := d && x.taxedSameSupplierBioPortionBeforeUntaxedDyedBlend
  let line := if bio then 19 else fuelUseLine d x.repeatedInsideBulk x.supplierCreditCard x.purpose
  let proof := x.claimantEligible && x.completeTimelyUniqueEvidenceAndClaim &&
    (!d || (x.sellerAndBuyerAttestNoVisibleDye && !x.forExemptBusOrFarming))
  let dates := d || ((line != 7 || x.bought.any (fun t => t.valid && t.stamp ≥ 20020101)) &&
                     (line != 8 || x.receiptDate.any (fun t => t.valid && t.stamp ≥ 20110101)))
  let refund := if bio then (if proof then x.paidMills else 0)
    else ExciseReimbursement.useRefund d x.purpose proof (line != 0 && dates) false x.paidMills
  let vendor := (x.vendor.filter (fun t => t.issued.valid && t.relied.valid &&
     t.replaced.all (·.valid))).map ExciseReimbursement.refundToVendor
  let exported := refund > 0 && !d && line == 2
  let sold := vendor.any (fun r => r.vendorRefundMills > 0)
  let due := (x.receiptDate.filter (·.valid)).map (California.Statute.plusDays 20)
  { purposeLine := line
    refundMills := refund
    quarterly := refund > 0 && (!d || x.useOrExport) && ExciseReimbursement.stateQuarter x.quarter (refund+x.earlierQualifyingUnclaimedMillsThisYear)
    anyDay := exported
    vendor := vendor
    gasPaidBy := if exported then due else none
    vendorPaidBy := if sold then due else none
    work := x.work.bind (fun w => (ExciseReimbursement.account w).toOption) }

def applyRepaidFuel (x : PumpClaimFacts) := some (repaidFuel x)
def constructionAndExport (t : Nat) : PumpClaimFacts :=
  { purpose := .exportOutside false false, paidMills := t, quarter := 2,
    claimantEligible := true, completeTimelyUniqueEvidenceAndClaim := true,
    vendor := some (ExciseReimbursement.farmSale false),receiptDate := some ⟨2025,9,22⟩,
    work := some ⟨true,true,true,3,0,4000,0,3000,some ⟨2025,10,18⟩⟩ }

theorem california_quarter_and_twenty_days :
    (repaidFuel (constructionAndExport 750000)).quarterly = false ∧
    (repaidFuel (constructionAndExport 750001)).quarterly = true ∧
    (repaidFuel (constructionAndExport 750000)).gasPaidBy = some ⟨2025,10,12⟩ ∧
    (repaidFuel (constructionAndExport 750000)).work.map (·.gasolineMills) = some 2448000 := by decide +kernel

def fuelRefund8101Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let gas := !x.diesel
  let useAmt (k : Nat) (b : Bool) := ratioIf (b && v.purposeLine == k) v.refundMills 1000
  let gLine (k : Nat) := useAmt k gas

  [[ratioIf gas v.refundMills 1000],
   [gLine 1],
   [gLine 2],
   [gLine 3],
   [gLine 4],
   [gLine 5],
   [gLine 6],
   [gLine 7],
   [gLine 8]]

def fuelRefund8102Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let gas := !x.diesel

  [[ok (gas && x.completeTimelyUniqueEvidenceAndClaim)],
   [ok (gas && v.quarterly), ok v.anyDay]]

def fuelRefund8109Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.gasPaidBy],
   [ok (v.anyDay && x.completeTimelyUniqueEvidenceAndClaim)]]

def fuelRefund60501Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let d := x.diesel
  let useAmt (k : Nat) (b : Bool) := ratioIf (b && v.purposeLine == k) v.refundMills 1000
  let dLine (k : Nat) := useAmt k d

  [[ratioIf d v.refundMills 1000],
   [ok (d && v.refundMills > 0)],
   [ratioIf d x.paidMills 1000],
   [ok (d && x.claimantEligible)],
   [ok (d && x.completeTimelyUniqueEvidenceAndClaim)],
   [countIf d v.purposeLine],
   [dLine 6],
   [dLine 7],
   [dLine 8],
   [dLine 9],
   [dLine 10],
   [traceIf (d && v.purposeLine == 10) "Exclude state and local public roads plus outside travel"],
   [checkIf (d && v.purposeLine == 10) "Verify federal military establishment and eligible road miles"],
   [dLine 13],
   [dLine 14],
   [dLine 15],
   [dLine 16],
   [dLine 17],
   [dLine 18],
   [dLine 19],
   [ok (d && x.completeTimelyUniqueEvidenceAndClaim)],
   [ok (d && x.completeTimelyUniqueEvidenceAndClaim)],
   [ok (d && x.sellerAndBuyerAttestNoVisibleDye)],
   [ok (d && x.sellerAndBuyerAttestNoVisibleDye)],
   [countIf d x.gallons],
   [countIf d v.purposeLine],
   [ok (d && v.purposeLine == 7 && x.completeTimelyUniqueEvidenceAndClaim)],
   [ok (d && v.quarterly)]]

def fuelRefund60502Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let sales := fractionProjection v.vendor (fun t => (Int.ofNat t.vendorRefundMills,1000))

  List.flatten
    [[[sales],
      [sales],
      [fractionProjection x.vendor (fun q => (Int.ofNat q.imposedTaxPaidMills,1000))],
      [ok (x.vendor.any (fun z => z.registeredFarmOrExemptBusSale))],
      [ok (x.vendor.any (fun z => z.registeredFarmOrExemptBusSale))]],
     List.replicate 5 [ok (x.vendor.any (fun z => z.completeTimelyUniqueFormAndInvoice))],
     [[ok (x.vendor.any (fun z => !z.visibleMoreThanDeMinimisDye))],
      [countIf x.vendor.isSome x.gallons],
      [ok (x.vendor.any (fun z => !z.includedOrCollected))],
      [ok (x.vendor.any (fun z => ExciseReimbursement.certificate z))],
      [ok (x.vendor.any (fun z => z.completeTimelyUniqueFormAndInvoice))],
      [ok (x.vendor.any (fun z => z.claimDays ≥ 7 && z.imposedTaxPaidMills ≥ 200000))]]]

def fuelRefund60503Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (v.vendor.map (fun z => z.certificateExpires))],
   [day (x.vendor.map (fun z => Procedure.months z.issued 12))],
   [day (x.vendor.bind (·.replaced))],
   [ok (x.vendor.any (fun z => z.authorizedSwornUnchangedCredibleCertificate))]]

def fuelRefund60512Rows (x : PumpClaimFacts) : TradeRows :=
  let v := repaidFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.vendorPaidBy],
   [ok (x.vendor.any (fun z => z.completeTimelyUniqueFormAndInvoice))]]

def fuelRefundUsesCalcRule (k : String) (x : PumpClaimFacts) : Option (Resolution PumpCredits) := do
  guard (["CA:8101@RTC8101.20124931","CA:8102@RTC8102.20036972","CA:8109@RTC8109.1997769","CA:60501@RTC60501.20154811","CA:60502@RTC60502.19977615","CA:60503@RTC60503.19983507","CA:60512@RTC60512.19953416"].contains k)
  let r ← applyRepaidFuel x
  return .onlyWhen true r r

theorem fuelRefundUsesCalc_exact (k : String) (x : PumpClaimFacts) (r : PumpCredits) :
    resolve (fuelRefundUsesCalcRule k) x = some r ↔ permits (fuelRefundUsesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FuelRefundUsesQuestion where
  | fuelRefund8101 (facts : PumpClaimFacts)
  | fuelRefund8102 (facts : PumpClaimFacts)
  | fuelRefund8109 (facts : PumpClaimFacts)
  | fuelRefund60501 (facts : PumpClaimFacts)
  | fuelRefund60502 (facts : PumpClaimFacts)
  | fuelRefund60503 (facts : PumpClaimFacts)
  | fuelRefund60512 (facts : PumpClaimFacts)
  deriving Repr, ToJson, FromJson

def fuelRefundUsesPlan : FuelRefundUsesQuestion → Plan TradeEffect
  | .fuelRefund8101 x => ⟨"CA:8101@RTC8101.20124931",fuelRefund8101Rows x⟩
  | .fuelRefund8102 x => ⟨"CA:8102@RTC8102.20036972",fuelRefund8102Rows x⟩
  | .fuelRefund8109 x => ⟨"CA:8109@RTC8109.1997769",fuelRefund8109Rows x⟩
  | .fuelRefund60501 x => ⟨"CA:60501@RTC60501.20154811",fuelRefund60501Rows x⟩
  | .fuelRefund60502 x => ⟨"CA:60502@RTC60502.19977615",fuelRefund60502Rows x⟩
  | .fuelRefund60503 x => ⟨"CA:60503@RTC60503.19983507",fuelRefund60503Rows x⟩
  | .fuelRefund60512 x => ⟨"CA:60512@RTC60512.19953416",fuelRefund60512Rows x⟩

abbrev fuelRefundUsesRule := readPlan fuelRefundUsesPlan
theorem fuelRefundUses_cases (k : String) (x : FuelRefundUsesQuestion) (v : Judgments TradeEffect) :
    resolve (fuelRefundUsesRule k) x = some v ↔ permits (fuelRefundUsesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
