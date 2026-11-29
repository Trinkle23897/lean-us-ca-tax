import TaxLaw.PenaltyGrounds
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
structure Emergency where
 believesDelayJeopardizesCollection : Bool
 noticeServed : Date
 paid : Option Date
 reconsiderationFiled : Option Date
 necessarySecurityDepositedAtFiling : Bool
 hearingApplication : Option Date
 enumeratedGroundAndFactsLawWritten : Bool
 goodCauseAndAgencyAllowsLate : Bool
 propertySeizedAfterOrder : Bool
 deriving Repr,ToJson,FromJson
structure Remedies where
 immediatelyPayable : Bool
 tenDayEnd : Date
 petitionOnTimeWithRequiredSecurity : Bool
 finalUnpaidAtTen : Bool
 hearingAdmissible : Bool
 mayStillCollectDuringHearingNoSecurity : Bool
 saleSuspendedDuringHearing : Bool
 deriving Repr,DecidableEq,ToJson
def byDays (serv : Date) (n : Nat) (done : Option Date) :=
 done.any (fun d => serv.stamp ≤ d.stamp && d.stamp ≤ (California.Statute.plusDays n serv).stamp)
def immediate (e : Emergency) : Remedies :=
 let base := e.believesDelayJeopardizesCollection
 let filed := base && byDays e.noticeServed 10 e.reconsiderationFiled && e.necessarySecurityDepositedAtFiling
 let paid := byDays e.noticeServed 10 e.paid
 let canHear := base && e.enumeratedGroundAndFactsLawWritten && e.hearingApplication.isSome &&
   (byDays e.noticeServed 30 e.hearingApplication || e.goodCauseAndAgencyAllowsLate)
 ⟨base,California.Statute.plusDays 10 e.noticeServed,filed,base && !paid && !filed,
   canHear,canHear && !filed && !paid,canHear && e.propertySeizedAfterOrder⟩
theorem hearing_no_security (e : Emergency) (secured : Bool) :
 (immediate {e with necessarySecurityDepositedAtFiling := secured}).hearingAdmissible =
 (immediate e).hearingAdmissible := by rfl
theorem hearing_not_redetermination (e : Emergency) (a : Option Date) :
 (immediate {e with hearingApplication := a}).finalUnpaidAtTen =
 (immediate e).finalUnpaidAtTen := by rfl
def hearingOn (e : Emergency) : Except String Remedies :=
 if !e.noticeServed.valid || [e.paid,e.reconsiderationFiled,e.hearingApplication].any
    (fun t => t.any (fun d => !d.valid || d.stamp < e.noticeServed.stamp)) then
   .error "Verify eligible procedure, actual service, days and administrative decisions."
 else if byDays e.noticeServed 10 e.reconsiderationFiled && !e.necessarySecurityDepositedAtFiling then
   .error "Filed without required security. Confirm whether petition is effective."
 else .ok (immediate e)
def dieselHearing (onTime late : Bool) : Emergency :=
 ⟨true,⟨2025,2,3⟩,none,if onTime then some ⟨2025,2,13⟩ else none,onTime,
  some ⟨2025,3,if late then 6 else 5⟩,true,false,true⟩
def withoutLicense (diesel motor : Bool) (determined : Option Nat) (previous : Nat) (relieved : Bool) :=
 if relieved then 0 else
 match determined with
 | some tax => max (if motor then 0 else 50000) ((tax+2)/4)
 | none => if diesel then min (10000*(previous+1)) 50000 else 0
def backupQuarterCents (relieved : Bool) (taxCents otherInQuarterCents : Nat) :=
 let proposed := if relieved then 0 else max 200000 taxCents
 (decide (proposed>otherInQuarterCents),max proposed otherInQuarterCents)
theorem backup_tie_other (tax : Nat) :
 backupQuarterCents false tax (max 200000 tax) = (false,max 200000 tax) := by simp [backupQuarterCents]
theorem no_diesel_tax_ceiling (n : Nat) :
 withoutLicense true false none n false ≤ 50000 := by simp only [withoutLicense]; simp; omega
def rush_30241 : Article "CA:30241" :=
  ⟨direct (fun jeopardized : Bool => jeopardized) (fun _ => "Determine immediately, note jeopardy, and collect as payable now")⟩
def rush_32311 : Article "CA:32311" :=
  ⟨onFacts (fun e : Emergency => ((immediate e).immediatelyPayable,(immediate e).finalUnpaidAtTen))⟩
def rush_38431 : Article "CA:38431" :=
  ⟨rush_30241.rule⟩
def rush_46301 : Article "CA:46301" :=
  ⟨rush_32311.rule⟩
def rush_55101 : Article "CA:55101" :=
  ⟨rush_32311.rule⟩
def rush_60330 : Article "CA:60330" :=
  ⟨rush_30241.rule⟩
def rush_7698 : Article "CA:7698" :=
  ⟨rush_30241.rule⟩
def rush_8826 : Article "CA:8826" :=
  ⟨rush_30241.rule⟩
def rush_43350 : Article "CA:43350" :=
  ⟨rush_32311.rule⟩
def rush_45351 : Article "CA:45351" :=
  ⟨rush_32311.rule⟩
def rush_50120_1 : Article "CA:50120.1" :=
  ⟨rush_32311.rule⟩
def finalOnDefault_30242 : Article "CA:30242" :=
  ⟨onFacts (fun e : Emergency => (immediate e).finalUnpaidAtTen)⟩
def finalOnDefault_60331 : Article "CA:60331" :=
  ⟨finalOnDefault_30242.rule⟩
def finalOnDefault_7699 : Article "CA:7699" :=
  ⟨finalOnDefault_30242.rule⟩
def finalOnDefault_8827 : Article "CA:8827" :=
  ⟨finalOnDefault_30242.rule⟩
def finalOnDefault_38432 : Article "CA:38432" :=
  ⟨finalOnDefault_30242.rule⟩
def petition_30243 : Article "CA:30243" :=
  ⟨onFacts (fun e : Emergency => (immediate e).petitionOnTimeWithRequiredSecurity)⟩
def petition_32312 : Article "CA:32312" :=
  ⟨petition_30243.rule⟩
def petition_43351 : Article "CA:43351" :=
  ⟨petition_30243.rule⟩
def petition_45352 : Article "CA:45352" :=
  ⟨petition_30243.rule⟩
def petition_46302 : Article "CA:46302" :=
  ⟨petition_30243.rule⟩
def petition_50120_2 : Article "CA:50120.2" :=
  ⟨petition_30243.rule⟩
def petition_55102 : Article "CA:55102" :=
  ⟨petition_30243.rule⟩
def petition_60332 : Article "CA:60332" :=
  ⟨petition_30243.rule⟩
def petition_7700 : Article "CA:7700" :=
  ⟨petition_30243.rule⟩
def petition_8828 : Article "CA:8828" :=
  ⟨petition_30243.rule⟩
def hearing_38435 : Article "CA:38435" :=
  ⟨onFacts hearingOn⟩
def hearing_43352 : Article "CA:43352" :=
  ⟨onFacts hearingOn⟩
def hearing_45353 : Article "CA:45353" :=
  ⟨onFacts hearingOn⟩
def hearing_46303 : Article "CA:46303" :=
  ⟨onFacts hearingOn⟩
def hearing_50120_3 : Article "CA:50120.3" :=
  ⟨onFacts hearingOn⟩
def hearing_55103 : Article "CA:55103" :=
  ⟨onFacts hearingOn⟩
def hearing_60333 : Article "CA:60333" :=
  ⟨onFacts hearingOn⟩
def hearing_7700_5 : Article "CA:7700.5" :=
  ⟨onFacts hearingOn⟩
def send_43307 : Article "CA:43307" :=
  ⟨asRule (serviceMode true "43201")⟩
def send_55087 : Article "CA:55087" :=
  ⟨asRule (serviceMode true "55061")⟩
def send_7707 : Article "CA:7707" :=
  ⟨asRule (serviceMode true "7671")⟩
def taxAtOnce_30210 : Article "CA:30210" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (unlicensed,manufacturedOrBrought,noLongerHeld,amount) := q
    (unlicensed && manufacturedOrBrought && noLongerHeld,if unlicensed then amount else 0))⟩
def unlicensedDiesel_60360 : Article "CA:60360" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (listedUnlicensed,taxPenaltyInterest) := q
    if listedUnlicensed then taxPenaltyInterest else 0)⟩
def assessLicense_30211 : Article "CA:30211" :=
  ⟨onFacts (fun q : Bool × Option Nat × Nat × Bool =>
    let (unlicensed,determined,previous,effectiveWaiver) := q
    if unlicensed then withoutLicense false false determined previous effectiveWaiver else 0)⟩
def assessLicense_60361 : Article "CA:60361" :=
  ⟨onFacts (fun q : Bool × Option Nat × Nat × Bool =>
    let (unlicensed,determined,previous,effectiveWaiver) := q
    if unlicensed then withoutLicense true false determined previous effectiveWaiver else 0)⟩
def assessLicense_7726 : Article "CA:7726" :=
  ⟨onFacts (fun q : Bool × Option Nat × Nat × Bool =>
    let (unlicensed,determined,previous,effectiveWaiver) := q
    if unlicensed then withoutLicense false true determined previous effectiveWaiver else 0)⟩
def backup_60361_5 : Article "CA:60361.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (qualifiedOperator,taxCents,otherPenaltyQuarterCents,reliefGranted) := q
    (!(true && qualifiedOperator),backupQuarterCents reliefGranted taxCents otherPenaltyQuarterCents))⟩
def backup_7727 : Article "CA:7727" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (qualifiedOperator,taxCents,otherPenaltyQuarterCents,reliefGranted) := q
    (!(false && qualifiedOperator),backupQuarterCents reliefGranted taxCents otherPenaltyQuarterCents))⟩
def promptSale_30212 : Article "CA:30212" :=
  ⟨onFacts (fun a : ExciseSecurity.Amounts => (ExciseSecurity.full a,"Forthwith collect by seizure and sale"))⟩
def promptSale_60362 : Article "CA:60362" :=
  ⟨promptSale_30212.rule⟩
def promptSale_7728 : Article "CA:7728" :=
  ⟨onFacts (fun a : ExciseSecurity.Amounts => (ExciseSecurity.full a,"File with Controller for seizure and sale"))⟩
def action_60363 : Article "CA:60363" :=
  ⟨direct (fun requiredRequest : Bool => requiredRequest) (fun _ => "Attorney General must prosecute collection to final determination")⟩
def action_7729 : Article "CA:7729" :=
  ⟨action_60363.rule⟩
def certified_30213 : Article "CA:30213" :=
  ⟨onFacts (fun q : Bool × ExciseSecurity.Amounts =>
    let (certified,a) := q
    if certified then some (ExciseSecurity.full a,"prima facie indebtedness") else none)⟩
def certified_60364 : Article "CA:60364" :=
  ⟨certified_30213.rule⟩
def certified_7730 : Article "CA:7730" :=
  ⟨certified_30213.rule⟩
def penal_30215 : Article "CA:30215" :=
  ⟨onFacts (fun penalRuleApplies : Bool => penalRuleApplies)⟩
def penal_60366 : Article "CA:60366" :=
  ⟨penal_30215.rule⟩
def penal_7732 : Article "CA:7732" :=
  ⟨penal_30215.rule⟩
end TaxLaw.ExciseAssessment
