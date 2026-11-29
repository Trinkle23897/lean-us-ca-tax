import TaxLaw.OpenValuation
namespace TaxLaw.RestrictedLand
open SourceReading Procedure Merchants Lean
inductive Notice where
 | renewing
 | byOwner
 | byPublicOrNonprofit (properProtest : Bool)
 deriving DecidableEq, Repr, ToJson, FromJson
structure Nonrenewal where
 land : Land
 notice : Notice
 rescindedOrExpired : Bool
 hearingHeld : Bool
 yearsUntilEnd : Nat
 valueAtNewRestriction : Option Nat
 factoredBaseAppliesAtExpiry : Bool
 deriving Repr,ToJson,FromJson
def startAg : Notice → Nat → Bool
 | .renewing, _ => false
 | .byOwner, _ => true
 | .byPublicOrNonprofit protest, n => !protest || n < 6
theorem protest_delays_until_five (n : Nat) :
 startAg (.byPublicOrNonprofit true) n = true ↔ n ≤ 5 := by simp [startAg]; omega
def started (x : Nonrenewal) :=
 if historical x.land.treatment then x.notice != .renewing && x.hearingHeld
 else startAg x.notice x.yearsUntilEnd
def endValue (x : Nonrenewal) := x.valueAtNewRestriction.getD
 (if x.factoredBaseAppliesAtExpiry then x.land.unrestrictedFactoredBase
 else x.land.unrestrictedCashValue)
-- The weights also work if the end value is lower than the restricted value.
def discount (v : Value) (u rate n : Nat) : Value :=
 let p := 10000^n
 let m := (10000+rate)^n
 ⟨v.top*(m-p) + u*v.bottom*p,v.bottom*m⟩
theorem discount_identity (v : Value) (u rate n : Nat) :
 (discount v u rate n).top + v.top*10000^n =
 v.top*(10000+rate)^n + u*v.bottom*10000^n := by
 have h : 10000^n ≤ (10000+rate)^n := Nat.pow_le_pow_left (by omega) n
 simp only [discount]
 rw [Nat.add_right_comm, ←Nat.mul_add, Nat.sub_add_cancel h]
def assessment (x : Nonrenewal) :=
 if started x then discount (taxable x.land) (endValue x) (interest x.land.treatment) x.yearsUntilEnd
 else initialValue x.land
def usable (x : Nonrenewal) :=
 valid x.land && !x.rescindedOrExpired && (x.notice == .renewing ||
 (!x.land.reducedSpecialZone && x.yearsUntilEnd > 0 && x.yearsUntilEnd ≤ 99))
structure Quote where
 interestBP : Nat
 incomeDollars : Nat
 initialCents : Nat
 discounted : Bool
 assessedCents : Nat
 deriving Repr,ToJson,DecidableEq
def displayCents (v : Value) := (200*v.top+v.bottom)/(2*v.bottom)
def appraise (x : Nonrenewal) : Except String Quote :=
 if usable x then
 .ok ⟨interest x.land.treatment,net x.land,displayCents (initialValue x.land),
   started x,displayCents (assessment x)⟩
 else .error "需核对合同、地块、收益或期限。此估值路径不处理失效合同及安全区不续期。"
theorem no_hearing (x : Nonrenewal) (m : historical x.land.treatment)
 (h : x.hearingHeld = false) : assessment x = initialValue x.land := by
 simp [assessment,started,m,h]
def orchard (remains : Nat) : Nonrenewal :=
 ⟨⟨.openLand 150,true,none,65000,10000,0,100,false,3600000,1800000,false⟩,
  .byPublicOrNonprofit true,false,false,remains,none,true⟩
def zone : Nonrenewal :=
 {orchard 0 with land := {(orchard 0).land with reducedSpecialZone:=true},notice:=.renewing}
def historic (owner hearing : Bool) : Nonrenewal :=
 ⟨⟨.historical owner 50,true,some 70000,98000,17000,0,100,false,1300000,830000,false⟩,
  .byOwner,false,hearing,7,none,true⟩
def orchards : Article "CA:426" :=
  ⟨direct (fun x : Nonrenewal => usable x && !historical x.land.treatment && started x) assessment⟩
def afterHearing : Article "CA:439.3" :=
  ⟨direct (fun x : Nonrenewal => usable x && historical x.land.treatment && started x) assessment⟩
end TaxLaw.RestrictedLand
