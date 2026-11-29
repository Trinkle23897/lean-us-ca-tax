import TaxLaw.CorrectedRecord
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
open Remedy
structure Revision where
  reported : Personal.Input
  corrected : Personal.Input
  event : EventType
  assessment6203OrAmendmentFiled : Date
  taxpayerReported? : Option Date
  irsReported? : Option Date
  ordinaryNoticeEnds : Date
  ordinaryClaimEnds : Date
  sufficientReportsOnly2025AffectedNoOtherExtensionsOrOverride : Bool
  deriving Repr,ToJson,FromJson
structure CalendarResult where
  usChange : Int
  caChange : Int
  mustNotifyFTBBy : Option Date
  taxpayerMetDeadline : Option Bool
  amendedStateReturnRequiredBy18622b : Bool
  proposedDifferenceNominalEnd : Option Expiry
  nominalClaimEndIfOverpaid : Option Date
  deriving Repr,DecidableEq,ToJson
def firstReport (x : Revision) :=
  let date := x.taxpayerReported?
  match x.irsReported? with
  | none => date
  | some t => if date.any (fun d : Date => d.stamp ≤ t.stamp) then date else some t
def amended (r : Revision) (us ca : Int) : CalendarResult :=
  let x : Change := ⟨r.event,r.assessment6203OrAmendmentFiled,true,ca>0,firstReport r,r.ordinaryNoticeEnds⟩
  if mustAmend x then
    ⟨us,ca,some (byDate x),some (enough {x with earlierSufficientCAReport := r.taxpayerReported?}),
      x.event==.filedFederalAmendment,some (toPropose x),none⟩
  else
    let last := if x.event==.finalDetermination then claimUntil x.effective r.ordinaryClaimEnds
                else r.ordinaryClaimEnds
    ⟨us,ca,none,none,false,none,if ca<0 then some last else none⟩
theorem ftb_independent (r : Revision) (u c : Int) :
    (amended r u c).mustNotifyFTBBy.isSome = decide (c>0) := by
  simp only [amended,mustAmend]; split <;> simp_all
def changeTrigger (x : Revision) : Except String CalendarResult := do
  let date := x.assessment6203OrAmendmentFiled
  if !x.sufficientReportsOnly2025AffectedNoOtherExtensionsOrOverride ||
      !x.ordinaryNoticeEnds.valid || !x.ordinaryClaimEnds.valid || !date.valid || date.year<2026 ||
      (x.event==.filedFederalAmendment && x.irsReported?.isSome) ||
      (x.irsReported?.toList ++ x.taxpayerReported?.toList).any (fun k => !k.valid || k.stamp < date.stamp) then
    throw "Specify verified assessment or federal filing, notice and claim periods. Nominal dates only."
  let a ← Personal.calculate x.reported
  let b ← Personal.calculate x.corrected
  if !Sanctions.plain a || !Sanctions.plain b || x.reported.base.household.filing != x.corrected.base.household.filing then
    throw "Ordinary individual change only, no other taxes, refundable credits or different filing status."
  return amended x (b.federal.line.netTax-a.federal.line.netTax) (b.california.netTax-a.california.netTax)
def amendWage (day : Nat) (irs decrease amendment : Bool) : Revision :=
  let a := Sanctions.errorWage 9000 false
  let d := if day==0 then none else some (California.Date.mk 2029 3 day)
  let regular := California.Date.mk 2030 4 15
  ⟨if decrease then a.corrected else a.reported,if decrease then a.reported else a.corrected,
    if amendment then .filedFederalAmendment else .finalDetermination,⟨2028,9,14⟩,
    if irs then none else d,if irs then d else none,regular,regular,true⟩
end TaxLaw.ReturnsData
