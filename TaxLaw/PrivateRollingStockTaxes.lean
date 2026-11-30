import TaxLaw.MarketEntries
import TaxLaw.RailReassessment
import TaxLaw.RailRoll
import TaxLaw.RailDates
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure CaliforniaRailRoll where
  improvementCostCents : Nat := 0
  yearsAddedBeforeImprovement : Nat := 0
  yearsSinceImprovement : Nat := 0
  reportExtensionDays : Nat := 0
  requestGrantDays : Nat := 0
  overpaidCents : Nat := 0
  proposedCents : Nat := 0
  assessedValueCents : Nat := 0
  priorTaxCents : Nat := 0
  revisedCents : Nat := 0
  monthsLate : Nat := 0
  taxesStatewide : Nat := 0
  specialTaxes : Nat := 0
  specialAssessments : Nat := 0
  rollTotal : Nat := 0
  uniformValuation : Nat := 0
  taxesDueWhileResponsibleCents : Nat := 0
  relatedChargesCents : Nat := 0
  lienYear : Nat := 2025
  reportRequired : Bool := false
  oathAndAuthorizedSignature : Bool := false
  timelyExtensionCause : Bool := false
  ordinaryCare : Bool := false
  noWillfulNeglect : Bool := false
  reasonableCause : Bool := false
  disaster : Bool := false
  beyondControl : Bool := false
  swornReliefPetition : Bool := false
  timelyWrittenAbatement : Bool := false
  negligence : Bool := false
  willfulFraudOrReportOmittedWillfully : Bool := false
  auditAssessment : Bool := false
  refundOpen : Bool := false
  sameAudit : Bool := false
  outsidePeriod : Bool := false
  writtenSpecificGroundsAndAppraisal : Bool := false
  amendmentCompleteAndTimelyWithBoard : Bool := false
  inadvertentAmountError : Bool := false
  alternativeApprovedProcedure : Bool := false
  corporationEnded : Bool := false
  responsibleVoluntarilyDefaulted : Bool := false
  authorizedStateRequest : Bool := false
  writtenInterstateReciprocalLimitedRequest : Bool := false
  noticeDay : California.Date := ⟨2025,1,1⟩
  hearing : California.Date := ⟨2025,1,1⟩
  noticeOfChange : California.Date := ⟨2025,1,1⟩
  paid : California.Date := ⟨2025,1,1⟩
  delinquent : California.Date := ⟨2025,1,1⟩
  shortageLetter : California.Date := ⟨2025,1,1⟩
  penaltyLetter : California.Date := ⟨2025,1,1⟩
  filedReport : Option California.Date := none
  filedPetition : Option California.Date := none
  amended : Option California.Date := none
  cancellationFiled : Option California.Date := none
  verifiedExtendedLastDay : Option California.Date := none
  car : Option Railcars.RailYear := none
  calendar : Option Railcars.Calendar := none
  deriving Repr, FromJson, ToJson

structure CaliforniaRailAudit where
  regular : Railcars.Schedule
  reportBy : California.Date
  reportPct : Nat
  abated : Bool
  assessed : Option Railcars.RailBill
  improvementValue : Option Nat
  escapeAddition : Nat
  netEscape : (Nat × Nat)
  reviewBy : California.Date
  timely : Bool
  valid : Bool
  cured : Bool
  hearBy : Option California.Date
  decisionBy : Option California.Date
  additional : Option (California.Date × Nat × Nat)
  mayCancelPenalty : Bool
  cancelBy : California.Date
  mayCancelInterest : Bool
  officer : Nat
  averageRate : (Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def assessPrivateCar (x : CaliforniaRailRoll) : CaliforniaRailAudit :=
  let booking := x.calendar.getD ⟨x.lienYear,false,none,false⟩
  let regular := Railcars.schedule {booking with taxYear := x.lienYear}
  let due := Railcars.reportDue x.lienYear x.timelyExtensionCause x.timelyExtensionCause x.reportExtensionDays
  let late := x.reportRequired && !x.filedReport.any (fun t => t.valid && t.stamp ≤ due.stamp)
  let relieved := x.timelyWrittenAbatement && x.ordinaryCare && x.noWillfulNeglect && x.reasonableCause
  let pct := Railcars.failurePct late x.reasonableCause x.ordinaryCare (!x.noWillfulNeglect) x.timelyWrittenAbatement
  let dueReview := if x.outsidePeriod then Railcars.outsidePetition x.noticeDay booking.writtenRequest x.requestGrantDays
      else regular.petition
  let dueReview := if let some d := x.verifiedExtendedLastDay then
      (if d.valid && d.stamp ≥ dueReview.stamp then d else dueReview) else dueReview
  let timely := x.filedPetition.any (fun d => d.valid && d.stamp ≤ dueReview.stamp)
  let cured := x.amendmentCompleteAndTimelyWithBoard && x.amended.any (fun a => a.valid &&
    (x.outsidePeriod || a.stamp ≤ regular.amendmentCap.stamp))
  let valid := timely && (x.writtenSpecificGroundsAndAppraisal || cured)
  let escaped := if relieved && !x.willfulFraudOrReportOmittedWillfully then 0 else
    Railcars.penaltyAssessmentPercent x.auditAssessment x.willfulFraudOrReportOmittedWillfully x.negligence
  let proper := x.ordinaryCare && x.noWillfulNeglect && x.swornReliefPetition
  let reliefDate := Railcars.addDays 20 (if x.paid.stamp > x.penaltyLetter.stamp then x.paid else x.penaltyLetter)
  let request := x.alternativeApprovedProcedure || (x.swornReliefPetition && x.cancellationFiled.any
     (fun d => d.valid && d.stamp ≤ reliefDate.stamp))
  let cause := (x.beyondControl && x.reasonableCause && x.ordinaryCare && x.noWillfulNeglect &&
      x.paid.stamp ≤ (Railcars.addDays 30 x.delinquent).stamp) ||
      (x.inadvertentAmountError && x.paid.stamp ≤ (Railcars.addDays 10 x.shortageLetter).stamp)
  { regular := regular
    reportBy := due
    reportPct := pct
    abated := relieved
    assessed := if x.lienYear != 2025 || x.improvementCostCents > 0 then none else x.car.bind fun p =>
      (Railcars.assess25 (if x.reportRequired then {p with reportLateNoAbatement := pct > 0} else p)).toOption
    improvementValue := x.car.bind (fun p => (Railcars.valueRatio p.aaClass p.acquisitionAge x.yearsSinceImprovement x.yearsAddedBeforeImprovement).map (fun r => DRD.ratio r.1 r.2 x.improvementCostCents))
    escapeAddition := DRD.ratio escaped 100 x.assessedValueCents
    netEscape := Railcars.escapeOffset x.refundOpen x.sameAudit x.overpaidCents x.proposedCents
    reviewBy := dueReview
    timely := timely
    valid := valid
    cured := cured
    hearBy := if !valid then none else if x.outsidePeriod then x.filedPetition.map (Railcars.addDays 90) else some regular.hearBy
    decisionBy := if valid && x.hearing.valid then some (Railcars.addDays 45 x.hearing) else none
    additional := if x.revisedCents > x.priorTaxCents then some (Railcars.increased (x.revisedCents-x.priorTaxCents) x.monthsLate x.noticeOfChange x.paid) else none
    mayCancelPenalty := request && cause
    cancelBy := reliefDate
    mayCancelInterest := proper && x.disaster
    officer := if x.corporationEnded && x.responsibleVoluntarilyDefaulted then x.taxesDueWhileResponsibleCents+x.relatedChargesCents else 0
    averageRate := (x.taxesStatewide-x.specialTaxes-x.specialAssessments,x.rollTotal-x.uniformValuation) }

def applyAssessPrivateCar (x : CaliforniaRailRoll) := some (assessPrivateCar x)
def railRepairRoll (extraMinute : Bool) : CaliforniaRailRoll :=
  {car := some (Railcars.tank extraMinute false),reportRequired := true,
   filedReport := some ⟨2025,4,30⟩,filedPetition := some ⟨2025,9,20⟩,
   writtenSpecificGroundsAndAppraisal := true,hearing := ⟨2026,1,28⟩}

theorem rail_repair_and_petition_cutoffs :
    Railcars.assessableDays (Railcars.tank false false).presence2024 = 366 ∧
    Railcars.assessableDays (Railcars.tank true false).presence2024 = 276 ∧
    (assessPrivateCar (railRepairRoll true)).decisionBy = some ⟨2026,3,14⟩ ∧
    (assessPrivateCar {(railRepairRoll true) with filedPetition := some ⟨2025,9,24⟩}).decisionBy = none := by decide +kernel
def railAssessment11203Rows (x : CaliforniaRailRoll) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.car.any (fun z => Railcars.included z.car))],
   [ok (x.car.any (fun z => !Railcars.included z.car))],
   [ok (x.car.any (fun z => z.car.railroadOrAmtrakOwner))],
   [ok (x.car.any (fun z => z.car.throughOrMileageRailContract))],
   [ok (x.car.any (fun z => z.car.partOfRailroadPropertyAssessment))],
   [ok (x.car.any (fun z => z.car.privatePassengerOwnerPaysTransportation))],
   [ok (x.car.any (fun z => z.car.railroadOrAmtrakLessee))]]

def railAssessment11271Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"

  [[dateIf x.reportRequired v.reportBy],
   [ok x.oathAndAuthorizedSignature]]

def railAssessment11273Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ratioIf x.reportRequired v.reportPct 100],
   [ok v.abated]]

def railAssessment11292Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let cls (k : String) := num ((x.car.filter (fun p => p.aaClass == k)).map fun t => Railcars.life k t.acquisitionAge)

  [[centProjection v.assessed (fun z => z.allocatedFullValueCents)],
   [cls "S"],
   [cls "Q"],
   [cls "F"],
   [cls "P"],
   [cls "V"],
   [num ((x.car.filter (fun t => !["S","Q","F","P","V"].contains t.aaClass)).map (fun p => Railcars.life p.aaClass p.acquisitionAge))],
   [centProjection v.improvementValue (fun z => z)],
   [cashProjection x.car (fun z => z.capitalizedCostDollars)]]

def railAssessment11294Rows (x : CaliforniaRailRoll) : TradeRows :=
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[num (x.car.map (fun z => Railcars.daysExcluded z.presence2024))],
   [num (x.car.map (fun z => z.presence2024.substantiatedAdditionalDays))]]

def railAssessment11316Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay x.auditAssessment v.escapeAddition],
   [ok (v.abated && !x.willfulFraudOrReportOmittedWillfully)]]

def railAssessment11317Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay x.auditAssessment x.proposedCents],
   [pay x.auditAssessment v.netEscape.1,pay x.auditAssessment v.netEscape.2],
   [ratioIf (x.lienYear < 1981) 1 4]]

def railAssessment11338Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let outer := x.outsidePeriod

  [[dateIf (!outer) v.regular.standardPetition],
   [dateIf (!outer) v.reviewBy],
   [dateIf (!outer) v.regular.hearBy]]

def railAssessment11339Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let outer := x.outsidePeriod

  [[dateIf outer (Railcars.addDays 50 x.noticeDay)],
   [dateIf outer v.reviewBy],
   [traceIf (outer && !v.timely) "Final assessment, discretionary refund claim treatment"],
   [day (v.hearBy.filter fun _ => outer)]]

def railAssessment11340Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"
  let outer := x.outsidePeriod

  [[ok x.writtenSpecificGroundsAndAppraisal],
   [ok (v.timely && v.cured),dateIf (!outer) v.regular.amendmentCap]]

def railAssessment11341Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.decisionBy],
   [day (v.additional.map Prod.fst),centProjection v.additional (fun p => p.2.1+p.2.2)],
   [pay (x.priorTaxCents > x.revisedCents) (x.priorTaxCents-x.revisedCents)]]

def railAssessment11403Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let val (b : Bool) (n : Nat) := valueIf b n
  let pct := ratioIf (v.averageRate.2 > 0) v.averageRate.1 v.averageRate.2

  [[pct],
   [val true v.averageRate.1],
   [pct],
   [val true v.averageRate.2],
   [val true x.specialAssessments]]

def railAssessment11407Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.mayCancelInterest],
   [ok x.swornReliefPetition]]

def railAssessment11533Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let liable := x.corporationEnded && x.responsibleVoluntarilyDefaulted

  [[pay liable v.officer],
   [pay liable x.taxesDueWhileResponsibleCents],
   [ok x.responsibleVoluntarilyDefaulted],
   [traceIf liable "Collect through determination under chapters 2 and 3"]]

def railAssessment11597Rows (x : CaliforniaRailRoll) : TradeRows :=
  let v := assessPrivateCar x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.mayCancelPenalty],
   [dateIf (!x.alternativeApprovedProcedure) v.cancelBy],
   [ok x.alternativeApprovedProcedure]]

def railAssessment11655Rows (x : CaliforniaRailRoll) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (!x.authorizedStateRequest && !x.writtenInterstateReciprocalLimitedRequest)],
   [ok x.authorizedStateRequest],
   [traceIf x.writtenInterstateReciprocalLimitedRequest "Discretionary exchange solely for tax administration and taxpayer inspection at Sacramento"]]

def railcarValuationCalcRule (k : String) (x : CaliforniaRailRoll) : Option (Resolution CaliforniaRailAudit) := do
  guard (["CA:11203@RTC11203.19952201","CA:11271@RTC11271.19781209","CA:11273@RTC11273.2002664199","CA:11292@RTC11292.19952206","CA:11294@RTC11294.1977388","CA:11316@RTC11316.200526413","CA:11317@RTC11317.2006538619","CA:11338@RTC11338.20014079","CA:11339@RTC11339.200140710","CA:11340@RTC11340.1981113212","CA:11341@RTC11341.1981113213","CA:11403@RTC11403.19781209","CA:11407@RTC11407.198194712","CA:11533@RTC11533.198749821","CA:11597@RTC11597.2000105221.3","CA:11655@RTC11655.1982146520"].contains k)
  let r ← applyAssessPrivateCar x
  return .onlyWhen true r r

theorem railcarValuationCalc_exact (k : String) (x : CaliforniaRailRoll) (r : CaliforniaRailAudit) :
    resolve (railcarValuationCalcRule k) x = some r ↔ permits (railcarValuationCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RailcarValuationQuestion where
  | railAssessment11203 (facts : CaliforniaRailRoll)
  | railAssessment11271 (facts : CaliforniaRailRoll)
  | railAssessment11273 (facts : CaliforniaRailRoll)
  | railAssessment11292 (facts : CaliforniaRailRoll)
  | railAssessment11294 (facts : CaliforniaRailRoll)
  | railAssessment11316 (facts : CaliforniaRailRoll)
  | railAssessment11317 (facts : CaliforniaRailRoll)
  | railAssessment11338 (facts : CaliforniaRailRoll)
  | railAssessment11339 (facts : CaliforniaRailRoll)
  | railAssessment11340 (facts : CaliforniaRailRoll)
  | railAssessment11341 (facts : CaliforniaRailRoll)
  | railAssessment11403 (facts : CaliforniaRailRoll)
  | railAssessment11407 (facts : CaliforniaRailRoll)
  | railAssessment11533 (facts : CaliforniaRailRoll)
  | railAssessment11597 (facts : CaliforniaRailRoll)
  | railAssessment11655 (facts : CaliforniaRailRoll)
  deriving Repr, ToJson, FromJson

def railcarValuationPlan : RailcarValuationQuestion → Plan TradeEffect
  | .railAssessment11203 x => ⟨"CA:11203@RTC11203.19952201",railAssessment11203Rows x⟩
  | .railAssessment11271 x => ⟨"CA:11271@RTC11271.19781209",railAssessment11271Rows x⟩
  | .railAssessment11273 x => ⟨"CA:11273@RTC11273.2002664199",railAssessment11273Rows x⟩
  | .railAssessment11292 x => ⟨"CA:11292@RTC11292.19952206",railAssessment11292Rows x⟩
  | .railAssessment11294 x => ⟨"CA:11294@RTC11294.1977388",railAssessment11294Rows x⟩
  | .railAssessment11316 x => ⟨"CA:11316@RTC11316.200526413",railAssessment11316Rows x⟩
  | .railAssessment11317 x => ⟨"CA:11317@RTC11317.2006538619",railAssessment11317Rows x⟩
  | .railAssessment11338 x => ⟨"CA:11338@RTC11338.20014079",railAssessment11338Rows x⟩
  | .railAssessment11339 x => ⟨"CA:11339@RTC11339.200140710",railAssessment11339Rows x⟩
  | .railAssessment11340 x => ⟨"CA:11340@RTC11340.1981113212",railAssessment11340Rows x⟩
  | .railAssessment11341 x => ⟨"CA:11341@RTC11341.1981113213",railAssessment11341Rows x⟩
  | .railAssessment11403 x => ⟨"CA:11403@RTC11403.19781209",railAssessment11403Rows x⟩
  | .railAssessment11407 x => ⟨"CA:11407@RTC11407.198194712",railAssessment11407Rows x⟩
  | .railAssessment11533 x => ⟨"CA:11533@RTC11533.198749821",railAssessment11533Rows x⟩
  | .railAssessment11597 x => ⟨"CA:11597@RTC11597.2000105221.3",railAssessment11597Rows x⟩
  | .railAssessment11655 x => ⟨"CA:11655@RTC11655.1982146520",railAssessment11655Rows x⟩

abbrev railcarValuationRule := readPlan railcarValuationPlan
theorem railcarValuation_cases (k : String) (x : RailcarValuationQuestion) (v : Judgments TradeEffect) :
    resolve (railcarValuationRule k) x = some v ↔ permits (railcarValuationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
