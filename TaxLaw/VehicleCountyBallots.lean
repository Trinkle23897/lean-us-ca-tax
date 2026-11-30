import TaxLaw.MarketEntries
import TaxLaw.LocalWheels
import TaxLaw.VehicleAdValoremAndHousehold

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure CountyVehicleMeasures where
  car : AnnualVehicle
  countyAdopted : California.Date := ⟨2025,1,1⟩
  highwaySigned : California.Date := ⟨2025,1,1⟩
  assessmentVote : California.Date := ⟨2025,1,1⟩
  fareRiseWhileImposed : Option California.Date := none
  changeDay : Option California.Date := none
  ratification : Option California.Date := none
  ordinanceEnded : Option California.Date := none
  revisionReported : Option California.Date := none
  stateNetRateBP : Option Nat := none
  expressFeeDollars : Nat := 0
  priorCollections : Nat := 0
  expressYes : Nat := 0
  expressVoting : Nat := 0
  roadReceipts : Nat := 0
  roadAdmin : Nat := 0
  surchargeBP : Nat := 0
  surchargeYes : Nat := 0
  surchargeVoting : Nat := 0
  memberYes : Nat := 0
  members : Nat := 0
  voterYes : Nat := 0
  voting : Nat := 0
  earlierNetBP : Nat := 0
  programSetup : Nat := 0
  totalCollected : Nat := 0
  outstandingAdministration : Nat := 0
  outstandingLoss : Nat := 0
  estimate : Nat := 0
  revision : Nat := 0
  operatesHere : Bool := false
  highwayApprovedActive : Bool := false
  countyTermsValid : Bool := false
  highwayExempt : Bool := false
  sfCounty : Bool := false
  sfAddress : Bool := false
  dmvContract : Bool := false
  congestionFinding : Bool := false
  transitShortfall : Bool := false
  avoidsFareIncrease : Bool := false
  surchargeEffective : Bool := false
  validOrdinance : Bool := false
  certifiedCopySent : Bool := false
  uniformAllVehicles : Bool := false
  code53720 : Bool := false
  proposalsPriorToEffective : Bool := false
  voterAssessmentStillOperative : Bool := false

  deriving Repr, FromJson, ToJson

structure CountyVehicleCharges where
  annual : VehicleLicenseAssessment
  expressPermitted : Bool
  express : Nat
  fareStop : Bool
  surcharge : Bool
  transitCents : Option Nat
  start : California.Date
  change : Option California.Date
  observedWaiting : Bool
  ratified : Bool
  approved : Bool
  active : Bool
  netStateBP : Option Nat
  localBP : Option Nat
  assessmentCents : Option Nat
  distributed : Nat
  afterEnd : Bool
  correction : (Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def localMotorCharges (x : CountyVehicleMeasures) : CountyVehicleCharges :=
  let q := x.car
  let d := q.registrationDue
  let v := assessVehicle q
  let location := d.valid && x.operatesHere && q.subjectToRegistrationType
  let adopted := x.highwayApprovedActive && x.countyTermsValid && x.dmvContract && x.countyAdopted.valid &&
    d.year > x.countyAdopted.year && LocalLevies.timely x.highwaySigned d.year &&
    LocalLevies.continuation x.priorCollections x.expressYes x.expressVoting && x.expressFeeDollars ≤ 10
  let fareStop := LocalLevies.afterFareRise x.surchargeEffective x.fareRiseWhileImposed d
  let transit := x.sfCounty && x.surchargeEffective && !fareStop && x.dmvContract && x.surchargeBP ≤ 1500 &&
    LocalLevies.transitValid x.congestionFinding x.transitShortfall x.avoidsFareIncrease x.surchargeYes x.surchargeVoting
  let approved := x.sfCounty && x.validOrdinance && x.code53720 && x.certifiedCopySent && x.uniformAllVehicles &&
     x.dmvContract && FuelSale.atLeastTwoThirds x.memberYes x.members && FuelSale.strictMajority x.voterYes x.voting
  let start := LocalLevies.begin x.assessmentVote
  let waited := (California.Statute.plusDays 90 ⟨2013,1,1⟩).stamp ≤ d.stamp
  let retained := x.ratification.any (fun r => r.valid && 20130101 < r.stamp && r.stamp ≤ d.stamp)
  let prior := !x.proposalsPriorToEffective || (waited && retained && x.assessmentVote.valid)
  let active := approved && prior && x.voterAssessmentStillOperative && x.assessmentVote.valid && d.stamp ≥ start.stamp
  let change := (x.changeDay.filter (·.valid)).map LocalLevies.afterFiscalEnd
  let stateRate := if change.any (fun t => d.stamp < t.stamp) then some x.earlierNetBP else x.stateNetRateBP
  let bp := stateRate.bind LocalLevies.localAssessmentBP
  let afterEnd := x.ordinanceEnded.any (fun e => e.valid &&
    x.revisionReported.any (fun t => t.valid && t.year > e.year))
  { annual := v
    expressPermitted := adopted
    express := if adopted && location && !x.highwayExempt then x.expressFeeDollars else 0
    fareStop := fareStop
    surcharge := transit
    transitCents := if transit && location && !q.exemptRegistration && q.commercialPounds ≤ 4000 then v.license.map (DRD.ratio x.surchargeBP 100) else some 0
    start := start
    change := change
    observedWaiting := waited
    ratified := retained
    approved := approved
    active := active
    netStateBP := stateRate
    localBP := bp
    assessmentCents := if active && location && x.sfAddress && v.covered then bp.bind (fun n => v.license.map (fun _ => DRD.ratio n 10000 v.marketCents)) else some 0
    distributed := x.totalCollected-x.outstandingAdministration-x.outstandingLoss
    afterEnd := afterEnd
    correction := if afterEnd then LocalLevies.revenueCorrection x.estimate x.revision else (0,0) }

def applyLocalMotorCharges (x : CountyVehicleMeasures) := some (localMotorCharges x)
def fareFreeze (changed : Bool) : CountyVehicleMeasures :=
  {car := licensedVehicleExample, sfCounty := true, operatesHere := true,surchargeEffective := true,dmvContract := true,
   congestionFinding := true,transitShortfall := true,avoidsFareIncrease := true,
   surchargeYes := 200,surchargeVoting := 300,surchargeBP := 1500,
   fareRiseWhileImposed := if changed then some ⟨2025,1,1⟩ else none}

theorem transit_fare_increase_stops_charge :
   (localMotorCharges (fareFreeze false)).transitCents = some 5865 ∧
   (localMotorCharges (fareFreeze true)).transitCents = some 0 := by decide +kernel

def countyAssessment11103Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.expressPermitted],
   [ok (FuelSale.strictMajority x.expressYes x.expressVoting)]]

def countyAssessment11106Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let contract := ok x.dmvContract

  [[val true v.express],
   [val (x.expressFeeDollars ≤ 10) x.expressFeeDollars],
   [ok x.countyTermsValid],
   [ok x.countyTermsValid],
   [contract],
   [dateIf v.expressPermitted ⟨x.countyAdopted.year+1,1,1⟩],
   [val v.expressPermitted (x.roadReceipts-x.roadAdmin)]]

def countyAssessment11151Rows (x : CountyVehicleMeasures) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let county := ok x.sfCounty
  let contract := ok x.dmvContract

  [[contract],
   [county]]

def countyAssessment11152Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.surcharge],
   [ok (x.congestionFinding && x.transitShortfall && x.avoidsFareIncrease)],
   [ok (x.congestionFinding && x.transitShortfall)],
   [ok x.avoidsFareIncrease],
   [ok (FuelSale.atLeastTwoThirds x.surchargeYes x.surchargeVoting)]]

def countyAssessment11154Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let contract := ok x.dmvContract

  [[centProjection v.transitCents (fun z => z)],
   [ratioIf v.surcharge x.surchargeBP 10000],
   [contract],
   [traceIf v.surcharge "For public transit and repeal compliance only"]]

def countyAssessment11161Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let county := ok x.sfCounty
  let contract := ok x.dmvContract

  List.flatten
    [List.replicate 3 [county],
     [[contract],
      [pay true v.annual.marketCents],
      [ok x.operatesHere],
      [ok x.sfAddress],
      [centProjection v.assessmentCents (fun z => z)]]]

def countyAssessment11162Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let terms := ok x.validOrdinance

  [[ok v.approved],
   [ok (x.validOrdinance && x.code53720)],
   [terms],
   [ok x.code53720],
   [ok (FuelSale.atLeastTwoThirds x.memberYes x.members)],
   [ok (FuelSale.strictMajority x.voterYes x.voting)],
   [ok x.certifiedCopySent],
   [ok x.uniformAllVehicles]]

def countyAssessment11163Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let terms := ok x.validOrdinance
  let contract := ok x.dmvContract
  let localRate := fractionProjection v.localBP (fun n => (Int.ofNat n,10000))

  [[terms],
   [centProjection v.assessmentCents (fun z => z)],
   [localRate],
   [ratioIf true 2 100],
   [fractionProjection v.netStateBP (fun n => (Int.ofNat n,10000))],
   [localRate],
   [ok (v.localBP.any (fun z => z ≤ 200))],
   [day v.change],
   [dateIf v.approved v.start],
   [dateIf (x.assessmentVote.month ≤ 6) v.start],
   [dateIf (x.assessmentVote.month > 6) v.start],
   [terms],
   [terms],
   [contract],
   [contract],
   [traceIf x.dmvContract "Specify Part 5 refunds"],
   [val x.dmvContract x.programSetup],
   [val v.afterEnd v.correction.2]]

def countyAssessment11164Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let contract := ok x.dmvContract

  [[contract],
   [val true x.totalCollected],
   [val true x.outstandingAdministration],
   [val true x.outstandingLoss],
   [val true v.distributed],
   [traceIf x.dmvContract "DMV and FTB to arrange reporting"]]

def countyAssessment11165Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x

  [[traceIf v.active "Supplement apportionments"],
   [traceIf v.change.isSome "No reimbursement of revenue loss on increased state rate"]]

def countyAssessment11166Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let val (b : Bool) (n : Nat) := valueIf b n
  let d := x.car.registrationDue

  [[dateIf v.active ⟨d.year+1,1,1⟩,val v.active x.estimate],
   [dateIf v.active ⟨d.year+2,1,1⟩,val v.active x.revision]]

def countyAssessment11167Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok v.afterEnd],
   [val v.afterEnd v.correction.1],
   [traceIf (v.correction.1 > 0) "Fund continuously appropriated"],
   [val v.afterEnd v.correction.2],
   [traceIf v.afterEnd "Report to Controller"]]

def countyAssessment11152_5Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok v.fareStop],
   [day ((x.fareRiseWhileImposed.filter fun _ => v.fareStop).map (fun t => ⟨t.year+1,1,1⟩))]]

def countyAssessment11163_2Rows (x : CountyVehicleMeasures) : TradeRows :=
  let v := localMotorCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let pre := x.proposalsPriorToEffective

  [[ok (pre && v.active)],
   [ok (pre && v.observedWaiting)],
   [ok (pre && v.ratified)]]

def localVehicleAssessmentsCalcRule (k : String) (x : CountyVehicleMeasures) : Option (Resolution CountyVehicleCharges) := do
  guard (["CA:11103@RTC11103.19671221","CA:11106@RTC11106.19671221","CA:11151@RTC11151.19939661","CA:11152@RTC11152.19939661","CA:11154@RTC11154.19939661","CA:11161@RTC11161.20128382","CA:11162@RTC11162.20128382","CA:11163@RTC11163.20128382","CA:11164@RTC11164.20128382","CA:11165@RTC11165.20128382","CA:11166@RTC11166.20128382","CA:11167@RTC11167.20128382","CA:11152.5@RTC11152.5.19939661","CA:11163.2@RTC11163.2.20128382"].contains k)
  let r ← applyLocalMotorCharges x
  return .onlyWhen true r r

theorem localVehicleAssessmentsCalc_exact (k : String) (x : CountyVehicleMeasures) (r : CountyVehicleCharges) :
    resolve (localVehicleAssessmentsCalcRule k) x = some r ↔ permits (localVehicleAssessmentsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive LocalVehicleAssessmentsQuestion where
  | countyAssessment11103 (facts : CountyVehicleMeasures)
  | countyAssessment11106 (facts : CountyVehicleMeasures)
  | countyAssessment11151 (facts : CountyVehicleMeasures)
  | countyAssessment11152 (facts : CountyVehicleMeasures)
  | countyAssessment11154 (facts : CountyVehicleMeasures)
  | countyAssessment11161 (facts : CountyVehicleMeasures)
  | countyAssessment11162 (facts : CountyVehicleMeasures)
  | countyAssessment11163 (facts : CountyVehicleMeasures)
  | countyAssessment11164 (facts : CountyVehicleMeasures)
  | countyAssessment11165 (facts : CountyVehicleMeasures)
  | countyAssessment11166 (facts : CountyVehicleMeasures)
  | countyAssessment11167 (facts : CountyVehicleMeasures)
  | countyAssessment11152_5 (facts : CountyVehicleMeasures)
  | countyAssessment11163_2 (facts : CountyVehicleMeasures)
  deriving Repr, ToJson, FromJson

def localVehicleAssessmentsPlan : LocalVehicleAssessmentsQuestion → Plan TradeEffect
  | .countyAssessment11103 x => ⟨"CA:11103@RTC11103.19671221",countyAssessment11103Rows x⟩
  | .countyAssessment11106 x => ⟨"CA:11106@RTC11106.19671221",countyAssessment11106Rows x⟩
  | .countyAssessment11151 x => ⟨"CA:11151@RTC11151.19939661",countyAssessment11151Rows x⟩
  | .countyAssessment11152 x => ⟨"CA:11152@RTC11152.19939661",countyAssessment11152Rows x⟩
  | .countyAssessment11154 x => ⟨"CA:11154@RTC11154.19939661",countyAssessment11154Rows x⟩
  | .countyAssessment11161 x => ⟨"CA:11161@RTC11161.20128382",countyAssessment11161Rows x⟩
  | .countyAssessment11162 x => ⟨"CA:11162@RTC11162.20128382",countyAssessment11162Rows x⟩
  | .countyAssessment11163 x => ⟨"CA:11163@RTC11163.20128382",countyAssessment11163Rows x⟩
  | .countyAssessment11164 x => ⟨"CA:11164@RTC11164.20128382",countyAssessment11164Rows x⟩
  | .countyAssessment11165 x => ⟨"CA:11165@RTC11165.20128382",countyAssessment11165Rows x⟩
  | .countyAssessment11166 x => ⟨"CA:11166@RTC11166.20128382",countyAssessment11166Rows x⟩
  | .countyAssessment11167 x => ⟨"CA:11167@RTC11167.20128382",countyAssessment11167Rows x⟩
  | .countyAssessment11152_5 x => ⟨"CA:11152.5@RTC11152.5.19939661",countyAssessment11152_5Rows x⟩
  | .countyAssessment11163_2 x => ⟨"CA:11163.2@RTC11163.2.20128382",countyAssessment11163_2Rows x⟩

abbrev localVehicleAssessmentsRule := readPlan localVehicleAssessmentsPlan
theorem localVehicleAssessments_cases (k : String) (x : LocalVehicleAssessmentsQuestion) (v : Judgments TradeEffect) :
    resolve (localVehicleAssessmentsRule k) x = some v ↔ permits (localVehicleAssessmentsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
