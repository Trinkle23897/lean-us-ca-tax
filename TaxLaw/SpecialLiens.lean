import TaxLaw.RecklessCollection
namespace TaxLaw.SharedRemedies
open SourceReading Procedure Merchants Lean
inductive Tax where
 | tobacco | alcohol | energy | phone | hazard | waste | oil | tank | feeCollect | diesel | useFuel
 deriving DecidableEq,ToJson,FromJson,Repr
def hasJeopardyException (t : Tax) := t != .energy && t != .phone
def stampNotice (t : Tax) (x : TraderRights.ErrorLien) :=
 {x with jeopardy:=x.jeopardy && hasJeopardyException t,
         salesJointHolderAndStateInterests:=x.salesJointHolderAndStateInterests && (t != Tax.alcohol)}
def notice (t : Tax) (x : TraderRights.ErrorLien) := TraderRights.freeLien false (stampNotice t x)
theorem phone_notice_always (q : TraderRights.ErrorLien) :
 (notice .phone q).preliminaryRuleSatisfied=q.properMailDaysBefore.any (· ≥ 30) := by
 simp [notice,stampNotice,TraderRights.freeLien,hasJeopardyException]
theorem alcohol_holder_insufficient (q : TraderRights.ErrorLien)
 (h : q.facilitatesOrStateAndTaxpayerInterests=false) :
 (notice .alcohol q).canDiscretionarilyReleaseHere=false := by
 simp [notice,stampNotice,TraderRights.freeLien,h]
structure Erroneous where
 part : Tax
 facts : TraderRights.ErrorLien
 properProcedureAndDatesVerified : Bool
 deriving ToJson,FromJson,Repr
def removeError (e : Erroneous) := TraderRights.removeMistake
 ⟨false,stampNotice e.part e.facts,e.properProcedureAndDatesVerified⟩
def jeopardyLien (t : Tax) (urgent : Bool) : Erroneous :=
 let q := (TraderRights.julyRelease false urgent).facts
 ⟨t,{q with jeopardy:=true,properMailDaysBefore:=some 29,salesJointHolderAndStateInterests:=true},true⟩
def thresholdNext (operativeCents indexedCents : Nat) :=
 let floorAmount := max 230000 operativeCents
 if indexedCents < floorAmount+10000 then floorAmount else ((indexedCents+5000)/10000)*10000
theorem threshold_floor (old n : Nat) :
 230000≤thresholdNext old n ∧ old≤thresholdNext old n := by
 simp only [thresholdNext]; split <;> omega
def seizure (alsoRefund : Bool) (d : TraderRights.Demand) :=
 let covered := !d.jeopardy
 (covered && d.saleCostsCents>d.liabilityCents, covered && !d.writtenExemptionNoticeGiven,
  alsoRefund && covered && d.advocateWelfareFinding, if alsoRefund then TraderRights.maxRefund d else 0)
def returnLevy (exceptDanger danger unlawful planCompliant authorized aidsJoint : Bool) :=
 let restricted := unlawful || (planCompliant && !authorized)
 let active := !(exceptDanger && danger)
 (active && (restricted || aidsJoint), active && restricted)
theorem danger_exception_only (d a b c : Bool) :
 (returnLevy false d true a b c).1=true ∧ (returnLevy true true true a b c).1=false := by
 simp [returnLevy]
def bankAward (directError cooperationOrWaiver : Bool) (incurred filed received : Date)
 (customaryPaidNotReimbursed overdraftReasonablePaid : Nat) :=
 (if directError && cooperationOrWaiver && DefaultSale.noticeWindow 0 90 incurred filed
    then some (customaryPaidNotReimbursed+overdraftReasonablePaid) else none,
  California.Statute.plusDays 30 received)
def mistaken_30459_5 : Article "CA:30459.5" :=
  ⟨onFacts (notice .tobacco)⟩
def mistaken_32475 : Article "CA:32475" :=
  ⟨onFacts (notice .alcohol)⟩
def mistaken_40215 : Article "CA:40215" :=
  ⟨onFacts (notice .energy)⟩
def mistaken_41175 : Article "CA:41175" :=
  ⟨onFacts (notice .phone)⟩
def mistaken_43526 : Article "CA:43526" :=
  ⟨onFacts (notice .hazard)⟩
def mistaken_45871 : Article "CA:45871" :=
  ⟨onFacts (notice .waste)⟩
def mistaken_46626 : Article "CA:46626" :=
  ⟨onFacts (notice .oil)⟩
def mistaken_50156_15 : Article "CA:50156.15" :=
  ⟨onFacts (notice .tank)⟩
def mistaken_55336 : Article "CA:55336" :=
  ⟨onFacts (notice .feeCollect)⟩
def mistaken_60633_2 : Article "CA:60633.2" :=
  ⟨onFacts (notice .diesel)⟩
def mistaken_9275 : Article "CA:9275" :=
  ⟨onFacts (notice .useFuel)⟩
def advocateDuty_30459_2 : Article "CA:30459.2" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_40212 : Article "CA:40212" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_41172 : Article "CA:41172" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_43523 : Article "CA:43523" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_45868 : Article "CA:45868" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_46623 : Article "CA:46623" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_50156_12 : Article "CA:50156.12" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_55333 : Article "CA:55333" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_60632 : Article "CA:60632" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_9272 : Article "CA:9272" :=
  ⟨onFacts (seizure true)⟩
def advocateDuty_32472 : Article "CA:32472" :=
  ⟨advocateDuty_9272.rule⟩
def advocateDuty_8272 : Article "CA:8272" :=
  ⟨onFacts (seizure false)⟩
def giveBack_30459_2A : Article "CA:30459.2A" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (jeopardy,unlawful,compliant,agreementPermits,jointGood) := q
    returnLevy true jeopardy unlawful compliant agreementPermits jointGood)⟩
def giveBack_41172_5 : Article "CA:41172.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (jeopardy,unlawful,compliant,agreementPermits,jointGood) := q
    returnLevy false jeopardy unlawful compliant agreementPermits jointGood)⟩
def bank_45870 : Article "CA:45870" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date × Date × Nat × Nat =>
    let (error,responded,costsDate,claim,received,directPaid,overdraft) := q
    bankAward error responded costsDate claim received directPaid overdraft)⟩
def bank_46625 : Article "CA:46625" :=
  ⟨bank_45870.rule⟩
def bank_50156_14 : Article "CA:50156.14" :=
  ⟨bank_45870.rule⟩
def suspend_9276 : Article "CA:9276" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (mailWithDate,lead) := q
    mailWithDate && lead≥60)⟩
end TaxLaw.SharedRemedies
