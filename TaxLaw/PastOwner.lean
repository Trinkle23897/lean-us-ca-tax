import TaxLaw.HistoricalGrants
namespace TaxLaw.Weather
open SourceReading Procedure Merchants Lean
inductive Storm where
  | feb1986 | quake1989 | other
  deriving DecidableEq,ToJson,FromJson,Repr
structure Resident where
  event : Storm
  governorAnd170OrdinanceForEvent : Bool
  realtyOrManufacturedHome : Bool
  qualifyingMarchFirst : Bool
  valueBefore : Nat
  lossFromEvent : Nat
  acquired : Date
  timely170 : Bool
  impounded : Bool
  assessorReceivedClaim : Date
  subsequentBadFaithFinding : Bool
  correctedIssued : Option Date
  correctedReceived : Option Date
  deriving Repr,ToJson,FromJson
def qualifies86 (r : Resident) := r.event == .feb1986 && r.governorAnd170OrdinanceForEvent &&
   r.realtyOrManufacturedHome && r.qualifyingMarchFirst
def qualifies89 (r : Resident) := r.event == .quake1989 && r.governorAnd170OrdinanceForEvent &&
   r.realtyOrManufacturedHome && r.acquired.stamp ≤ 19891017 && r.valueBefore > 0 &&
   (if r.qualifyingMarchFirst then r.lossFromEvent ≥ 5000 || 10*r.lossFromEvent ≥ r.valueBefore
     else decide (5*r.lossFromEvent ≥ r.valueBefore))
def applicablePast (quake : Bool) (r : Resident) :=
  if quake then qualifies89 r && r.assessorReceivedClaim.stamp ≤ 19891210
  else qualifies86 r && r.lossFromEvent ≥ 10000 && r.assessorReceivedClaim.stamp ≤ 19860410
def regularPast (quake : Bool) (r : Resident) := applicablePast quake r && !r.impounded && r.timely170
def payDay (quake : Bool) (r : Resident) : Option Date :=
  (if quake then r.correctedReceived else r.correctedIssued).map (California.Statute.plusDays 30)
def payRule (quake : Bool) := direct (regularPast quake)
  (fun r => (payDay quake r, r.subsequentBadFaithFinding,
    "No penalty or interest during deferral. Later default or adverse good faith finding carries delinquency penalty."))
structure Supplemental where
  owner : Resident
  authorizedUnpaidNondelinquentChapter3_5 : Bool
  correctedMailed : Date
  originalDelinquencyOfFirst89OrSecond86 : Date
def addedRoll (quake : Bool) :=
  direct (fun s : Supplemental => s.authorizedUnpaidNondelinquentChapter3_5 && applicablePast quake s.owner)
    (fun s => Parcel.later (monthEndAfter s.correctedMailed 1) s.originalDelinquencyOfFirst89OrSecond86)
def definition86 : Article "CA:181" := ⟨onFacts qualifies86⟩
def definition89 : Article "CA:197" := ⟨onFacts qualifies89⟩
def postpone86 : Article "CA:185" := ⟨payRule false⟩
def postpone89 : Article "CA:197.1" := ⟨payRule true⟩
def extra86 : Article "CA:191" := ⟨addedRoll false⟩
def extra89 : Article "CA:197.9" := ⟨addedRoll true⟩
def extension1990 : Article "CA:198.1" :=
  ⟨direct (fun eligibleOrdinanceDateFiscal : Bool × Date × Nat =>
    let (enacted,d,fy) := eligibleOrdinanceDateFiscal
    enacted && ((d.stamp == 19900410 && fy == 1989) || (d.stamp == 19891210 && fy == 1988)))
    (fun _ => (19901210,"No state reimbursement. Review literal reference to fiscal 1988–89."))⟩
theorem not_reopened (r : Resident) (late : 19891210 < r.assessorReceivedClaim.stamp) (quake : Bool) :
    applicablePast quake r = false := by
  cases quake <;> simp [applicablePast,Nat.not_le.mpr late,show ¬r.assessorReceivedClaim.stamp ≤ 19860410 by omega]
structure Postpone where
  chapterProperty : Bool
  deferred : Bool
  correctedDue : Option Date
  penaltyBadFaith : Bool
  deriving ToJson,Repr,DecidableEq
def original (r : Resident) : Except String Postpone := do
  let quake := r.event == .quake1989
  let dates := [r.acquired,r.assessorReceivedClaim] ++ r.correctedIssued.toList ++ r.correctedReceived.toList
  if !dates.all (·.valid) || r.acquired.stamp > r.assessorReceivedClaim.stamp ||
    r.assessorReceivedClaim.stamp < (if quake then 19891017 else 19860201) ||
    r.correctedIssued.any (fun d => d.stamp < r.assessorReceivedClaim.stamp) ||
    r.lossFromEvent > r.valueBefore || r.correctedReceived.any (fun d =>
      !r.correctedIssued.any (fun e => e.stamp ≤ d.stamp)) then
    throw "Check order and historical unadjusted deadlines, date of receipt and statutory exceptions."
  let ok := regularPast quake r
  return ⟨if quake then qualifies89 r else qualifies86 r,ok,
    if ok then payDay quake r else none,ok && r.subsequentBadFaithFinding⟩
def quakeHouse (n : Nat) : Resident :=
  ⟨.quake1989,true,true,true,120000,n,⟨1988,5,1⟩,true,false,⟨1989,12,5⟩,false,
   some ⟨1990,1,1⟩,some ⟨1990,1,9⟩⟩
end TaxLaw.Weather
