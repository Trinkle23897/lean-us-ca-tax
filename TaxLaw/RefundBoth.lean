import TaxLaw.RefundPeriod
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
def fourEnd (q : Claims) : Date :=
  let first := q.returnFiled.getD q.unextendedDue
  months (if first.stamp ≤ (months q.unextendedDue q.ordinaryExtensionMonths).stamp then
    laterDate q.unextendedDue first else q.unextendedDue) 48
def stateClaimEnd (q : Claims) (overpaidOn : Date) := laterDate (fourEnd q) (months overpaidOn 12)
theorem late_state (q : Claims) (d : Date) (filed : q.returnFiled = some d)
    (late : d.stamp > (months q.unextendedDue q.ordinaryExtensionMonths).stamp) :
    fourEnd q = months q.unextendedDue 48 := by simp [fourEnd,filed,Nat.not_le.mpr late]
structure YoungClaim where
  resident : Personal.Input
  federalWageWithheld : Nat
  filedBothFirstReturnsAndExplicitValidClaims : Date
  usGrantedSixMonths : Bool
  wageWithholdingOnlyNoElectionsOffsetsOrSpecialPeriods : Bool
  deriving Repr,ToJson,FromJson
structure Collectible where
  federalNetDue : Nat
  stateNetDue : Nat
  federalLimit : Window
  nominalStateEnd : Date
  stateTimely : Bool
  stateOverpayment : Nat
  stateBeforeOffsets : Nat
  totalAvailable : Nat
  deriving Repr,DecidableEq,ToJson
def date25 : Date := ⟨2026,4,15⟩
def originalClaims (day : Date) (monthsGiven held tax : Nat) : Claims :=
  ⟨date25,some day,day,monthsGiven,[⟨.wageWithholding,⟨2025,12,31⟩,held⟩],tax,0⟩
def individualRecovery (f c : Claims) : Collectible :=
  let federal := refundLimit f
  let d := stateClaimEnd c date25
  let timely := c.returnFiled.isSome && c.claimOrAgencyAllowance.stamp ≤ d.stamp
  let state := if timely then leftOver c else 0
  ⟨f.taxDue,c.taxDue,federal,d,timely,leftOver c,state,federal.maximumBeforeOffsets+state⟩
theorem no_automatic_refund (us ca : Claims) (lost : (refundLimit us).paidWithin = 0) :
    (individualRecovery us ca).totalAvailable = (individualRecovery us ca).stateBeforeOffsets := by
  have := (limited_by_both us).2
  simp only [individualRecovery]
  omega
def originalRefund (w : YoungClaim) : Except String Collectible := do
  let t ← Personal.calculate w.resident
  let day := w.filedBothFirstReturnsAndExplicitValidClaims
  let some l := w.resident.localTaxes? | throw "Supply California wage withholding in the resident ledger."
  if !w.wageWithholdingOnlyNoElectionsOffsetsOrSpecialPeriods || !day.valid || day.stamp < date25.stamp ||
    !(SALT.estimates l).isEmpty || t.federal.line.netTax < 0 || t.california.netTax < 0 ||
    t.federal.line.refundableCredits > 0 || t.california.otherRefundable > 0 || t.california.refundable != ({} : California.Refundables) then
    throw "Need calendar year, original resident returns claiming wage withholding, no other credits, offsets, anniversary or deadline adjustments."
  return individualRecovery
    (originalClaims day (if w.usGrantedSixMonths then 6 else 0) w.federalWageWithheld t.federal.line.netTax.toNat)
    (originalClaims day 6 l.caWithholding t.california.netTax.toNat)
def delayedRefund (extended : Bool) (year month day : Nat) : YoungClaim :=
  let paid := SALT.Ledger.mk true 8500 [] 0 0 none .income 0 0 none 0
  ⟨{Cases.baseline with localTaxes? := some paid},18500,⟨year,month,day⟩,extended,true⟩
def medicalPause (us unable terminal alreadyLastedYear expectedYear adequateProof empowered : Bool) :=
  unable && (terminal || (us && alreadyLastedYear) || expectedYear) && adequateProof && !empowered
theorem agent_no_pause (us unable terminal past year proof : Bool) :
    medicalPause us unable terminal past year proof true = false := by simp [medicalPause]
end TaxLaw.Remedy
