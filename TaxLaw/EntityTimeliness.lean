import TaxLaw.VeteranTimeliness
namespace TaxLaw.ParcelClaims
open SourceReading Procedure Merchants Lean
/-- §271 uses the EARLIER limit. §276.1 and §276.2 use the later. -/
def afterAcquisition (day : Date) :=
 California.Statute.plusDays 90 (months {day with day := 1} 1)
def entityDeadline (day : Date) :=
 let feb := California.Date.mk (day.year+1) 2 15
 let n := afterAcquisition day
 if n.stamp ≤ feb.stamp then n else feb
theorem shorter (d : Date) :
 (entityDeadline d).stamp ≤ (afterAcquisition d).stamp ∧
 (entityDeadline d).stamp ≤ (California.Date.mk (d.year+1) 2 15).stamp := by
 unfold entityDeadline; dsimp; split <;> omega
inductive Timing where
 | annual (timely : Bool)
 | acquisition (on : Date) (daysEligibleInFiscalYear : Nat)
 | irrevocable (confirmedFullDeadline : Date)
 deriving Repr,ToJson,FromJson
structure EntityClaim where
  occasion : Timing
  filed : Date
  fullTaxInterestAndPenaltyCents : Nat
  reliefUnderSelectedSectionAndCountingConventionsConfirmed : Bool
  paid : Bool
  filedAndGrantedBeforeRollComplete : Bool
  deriving Repr,ToJson,FromJson
/-- Exact units of 1/36500 cent for §271 after commencement. The $250
    ceiling reaches only the qualified portion; the balance stays due. -/
def retained (t days deniedPercent : Nat) := min (t*days*deniedPercent) (25000*36500)
def eligible (t days : Nat) := t*days*100
theorem late_cap (t days p : Nat) : retained t days p ≤ 25000*36500 := Nat.min_le_right _ _
theorem exact_relief (t days p : Nat) (h : p≤100) :
 eligible t days-retained t days p + retained t days p = eligible t days := by
 have b := Nat.mul_le_mul_left (t*days) h
 unfold eligible retained; omega
structure RollCorrection where
  fullAcquisitionBy : Option Date
  beforeCapPercent : Nat
  originallyEligibleUnits : Nat
  retainedOnEligibleUnits : Nat
  remainderUnqualifiedUnits : Nat
  refundUnits : Nat
  cancelUnits : Nat
  mustCorrectRoll : Bool
  deriving Repr,DecidableEq,ToJson
def remedy (x : EntityClaim) (due : Option Date) (days lost : Nat) : RollCorrection :=
 let gross := x.fullTaxInterestAndPenaltyCents
 let b := eligible gross days
 let p := retained gross days lost
 let r := b-p
 ⟨due,100-lost,b,p,gross*36500-b,if x.paid then r else 0,if x.paid then 0 else r,
   !x.filedAndGrantedBeforeRollComplete⟩
theorem unrepeated (x : EntityClaim) (due : Option Date) (days p : Nat) :
 let d := remedy x due days p
 d.refundUnits=0 ∨ d.cancelUnits=0 := by
 cases h : x.paid <;> simp [remedy,h]
def returned (x : EntityClaim) : Except String RollCorrection := do
 if !x.reliefUnderSelectedSectionAndCountingConventionsConfirmed || !x.filed.valid || x.filed.stamp<20250101 then
    throw "Verify the 2025 statutory version, eligibility, claim, holidays, limitation periods and active days."
 match x.occasion with
 | .annual timely =>
   return remedy x none 365 (if timely then 0 else if x.filed.stamp≤20260101 then 10 else 15)
 | .acquisition day days =>
   if !day.valid2025 || day.stamp≤20250101 || x.filed.stamp<day.stamp ||
      days>365 || (day.stamp<20250701 && days != 365) then throw "Review fiscal-year proration."
   let due := entityDeadline day
   return remedy x (some due) days (if x.filed.stamp≤due.stamp then 0 else 15)
 | .irrevocable due =>
   if !due.valid then throw "Invalid filing deadline"
   return remedy x (some due) 365 (if x.filed.stamp≤due.stamp then 0 else 15)
def freeClinic (late : Bool) : EntityClaim :=
 ⟨.acquisition ⟨2025,9,22⟩ 282,⟨2025,12,if late then 31 else 30⟩,365000,true,false,false⟩
def day805 (p : Date × Bool × Nat) :=
 let (date,late,otherwisePermittedCents) := p
 if date.valid2025 && late && date.stamp≤20250801 then 80*otherwisePermittedCents else 0
def lostAnnual : Article "CA:270" :=
  ⟨direct (fun p : EntityClaim => match p.occasion with | .annual false => true | _ => false) returned⟩
def purchaseClock : Article "CA:271" :=
  ⟨direct (fun p : EntityClaim => match p.occasion with | .annual _ => false | _ => true) returned⟩
def transfer : Article "CA:271.5" :=
  ⟨direct (fun x : Bool × Date => x.1)
   (fun (_listedExemptPropertyTransferred,day) => (day,"Cease exemption, apply escape assessment and review any separate new claim."))⟩
def correct : Article "CA:272" :=
  ⟨direct (fun p : EntityClaim => p.reliefUnderSelectedSectionAndCountingConventionsConfirmed)
   (fun p => (!p.filedAndGrantedBeforeRollComplete, p.paid))⟩
def lateVessel : Article "CA:275.5" :=
  ⟨onFacts day805⟩
def lateAircraft : Article "CA:276.5" :=
  ⟨onFacts day805⟩
end TaxLaw.ParcelClaims
