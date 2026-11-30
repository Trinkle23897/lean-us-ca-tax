import TaxLaw.EngineCreditRatings

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def alternativeFilingRows (x : PriorVehicle) : CreditRows :=
  let q := x.ratings
  let a := vehicleQualified x
  let k := vehicleKnown x
  let m := motorCredit x
  let kind := q.system
  let covered := phasedModel q
  let pct := manufacturerPercent x
  let cutoff := vehicleCutoff x
  let balance := motorBalance x
  -- Manufacturer phaseout, depreciation split, seller and basis rules.
  [[rateWhen (k && covered) (100*pct)],
   [countWhen (k && covered && x.firstSixtyThousand.isSome)
                (((x.firstSixtyThousand.map motorQuarter).getD 0)+2)],
   [money (a && covered) (vehicleTentative x)],
   [rateWhen (k && covered && pct == 50) 5000],
   [rateWhen (k && covered && pct == 25) 2500],
   [rateWhen (k && covered && pct == 0) 0],
   [note covered "Aggregate employers under §52(a)/(b) for post-2005 domestic sales."],
   [note covered "Disregard §1563(b)(2)(C)."],
   [note covered "Passenger or light-truck hybrid or lean-burn vehicle."],
   [money a (businessMotor x),money balance.isSome ((balance.map CreditLot.dollars).getD 0),
    requireReview (a && balance.isNone) "Check old purchase with later placement, prior uses or recapture before Form 3800."],
   [money a (personalMotor x)],
   [note k "Apply special motor vehicle rules."],
   [countWhen (x.roadNonrail && x.wheels ≥ 4) x.wheels],
   [countWhen k q.cityTenths],
   [note k "Vehicle classification follows EPA Title II rules."],
   [money a m,note (a && exemptSeller x) "Reduce seller cost of goods sold."],
   [note (a && kind != .hybrid) "Reduce duplicate deductions and credits."],
   [money (a && kind == .alternative) m],
   [money (a && (kind == .fuelCell || kind == .leanBurn)) m],
   [clause x.sellerToExempt50b3or4 (!exemptSeller x) (.rateBps 10000)],
   [money x.foreignProperty50b1 0,money k x.excludedCreditFor179],
   [requireReview x.recaptureIssue "Apply regulations on disqualification or lease shorter than economic life."],
   [money x.electedOut 0],
   [note (x.emissionsCompliant && x.safetyCompliant) "Safety and emissions complied with."],
   [note x.emissionsCompliant "Applicable federal or waived state emissions standards."],
   [note x.safetyCompliant "Title 49 motor vehicle safety requirements."],
   [note true "Plug-in conversion provision repealed."],
   [note true "Treasury implements the credit."],
   [note true "Transportation and EPA coordinate vehicle certification rules."],
   -- Date of purchase controls termination. Date of service controls tax year.
   [clause x.bought.valid (x.bought.stamp > cutoff) (.date x.bought)],
   [countWhen (kind == .fuelCell) cutoff],
   [countWhen covered cutoff],
   [countWhen (kind == .hybrid && !motorLight q) cutoff],
   [countWhen (kind == .alternative) cutoff]]

inductive AlternativeMotorIssue where
  | olderCar (x : PriorVehicle)
  deriving Repr, ToJson, FromJson

def alternativeVehiclePlan : AlternativeMotorIssue → Plan CreditEffect
  | .olderCar x => ⟨"US:30B",cellOrLeanRows x ++ hybridMotorRows x ++
                            alternativeMotorRows x ++ alternativeFilingRows x⟩
abbrev priorMotorRule := readPlan alternativeVehiclePlan
theorem priorMotor_cases (k : String) (x : AlternativeMotorIssue) (v : Judgments CreditEffect) :
    resolve (priorMotorRule k) x = some v ↔ permits (priorMotorRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
