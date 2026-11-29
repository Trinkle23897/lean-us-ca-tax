import TaxLaw.LateActions
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
open Remedy
structure LateBoth where
  resident : Personal.Input
  federalWageWithheld : Nat
  us : Payment
  california : Payment
  usSixMonthFilingExtension : Bool
  ftbBasedOnFederalDetermination : Bool
  ftbRebuts : Bool
  signedRegularOrdinaryFullyCorrectNoOtherReliefDemandOrRates : Bool
  deriving Repr,ToJson,FromJson
structure Bill where
  us : LateRow
  california : LateRow
  statePresumed : Bool
  totalLateCents : Nat
  deriving Repr,DecidableEq,ToJson
def cross (x : LateBoth) :=
  let both := x.us.filed.stamp > (months date25 (if x.usSixMonthFilingExtension then 6 else 0)).stamp &&
    x.california.filed.stamp > (months date25 6).stamp
  presumedRelief both x.ftbBasedOnFederalDetermination x.us.filingReasonableWithoutNeglect x.ftbRebuts
theorem rebuttal (x : LateBoth) (r : x.ftbRebuts) : cross x = false := by simp [cross,presumedRelief,r]
def allowed (t : Payment) :=
  t.filed.valid && t.remainingPaidInOnePayment.valid && t.filed.stamp>20251231 &&
    t.remainingPaidInOnePayment.stamp>date25.stamp &&
    !(t.fraudulentFailure && t.filingReasonableWithoutNeglect)
def combinedLate (x : LateBoth) : Except String Bill := do
  let t ← Personal.calculate x.resident
  let some s := x.resident.localTaxes? | throw "Supply withholding in local taxes."
  if !x.signedRegularOrdinaryFullyCorrectNoOtherReliefDemandOrRates ||
    !allowed x.us || !allowed x.california || !(SALT.estimates s).isEmpty ||
    (cross x && x.california.fraudulentFailure) then
    throw "Only ordinary full-year 2025 individual, withholding and one late balance payment. Confirm due dates and all agency findings."
  let g := ordinaryLate true x.usSixMonthFilingExtension
    (t.federal.line.netTax.toNat-x.federalWageWithheld) x.us
  let c := ordinaryLate false true (t.california.netTax.toNat-s.caWithholding)
    {x.california with filingReasonableWithoutNeglect := x.california.filingReasonableWithoutNeglect || cross x}
  -- §19131(b) counts any effective extension. FTB describes the small
  -- balance minimum once past October. Refuse if this distinction matters.
  if c.filingPenaltyMonths > 0 && c.filingCents < floorCents false c.originalUnpaidDollars true then
    throw "Small unpaid California balance. Confirm survival of the extension for §19131(b) and FTB treatment."
  return ⟨g,c,cross x,g.totalCents+c.totalCents⟩
def overduePair (afterOct : Nat) (reasonable rebut : Bool) : LateBoth :=
  let f := California.Statute.plusDays afterOct ⟨2026,10,15⟩
  let row := Payment.mk f ⟨2026,12,31⟩ false false false
  let s := SALT.Ledger.mk true 4356 [] 0 0 none .income 0 0 none 0
  ⟨{Cases.baseline with localTaxes? := some s},12655,{row with filingReasonableWithoutNeglect := reasonable},
    row,true,reasonable,rebut,true⟩
def smallState : LateBoth :=
  let x := overduePair 61 false false
  let l := x.resident.localTaxes?.map (fun a => {a with caWithholding := 4756})
  {x with resident := {x.resident with localTaxes? := l}}
end TaxLaw.Additions
