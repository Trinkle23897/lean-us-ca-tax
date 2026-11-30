import TaxLaw.MarketEntries
import TaxLaw.FuelPenalty

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Preparers.Security
structure InspectionCharges where
  dyeClass : Bool := false
  knownTaxableSale : Bool := false
  taxableUseKnownDye : Bool := false
  willfulAlteration : Bool := false
  knownAlterationTaxableSale : Bool := false
  gallons : Nat := 0
  priorDyePenalties : Nat := 0
  personalDyePenaltiesSinceEnactment : Nat := 0
  chemicalFinding : Bool := false
  fraudOrAnalysisMistake : Bool := false
  mathClaim : Bool := false
  willfulOfficer : Bool := false
  security : Preparers.Security := ⟨[],0,0,false,false⟩
  refusals : Nat := 0
  refusalCause : Bool := false
  priorDisplayPenalties : Nat := 0
  affectedVesselsInSuccessiveMonths : List (List Nat) := []
  continuingDays : List Nat := []
  knownResaleFailures : Nat := 0
  knownRetailOffers : Nat := 0
  unexcusedAbsentReports : Nat := 0
  unexcusedIncorrectReports : Nat := 0
  deriving Repr, ToJson, FromJson
/-- Every entry is the list of vessel IDs in one month. Each distinct
    vessel in the month bears the same prior-month multiplier. -/
def displayCharges (prior : Nat) : List (List Nat) → Nat
  | [] => 0
  | vessels :: rest =>
    let n := vessels.eraseDups.length
    500*n*(1+prior) + displayCharges (prior+n) rest
structure FuelCharges where
  dye : Nat
  systemIncidents : Nat
  systemDefaults : Nat
  refusal : Nat
  registrationDisplay : Nat
  registration : Nat
  offers : Nat
  reports : Nat
  reviewLimited : Bool
  specifiedReviewAvailable : Bool
  deriving Repr, DecidableEq, ToJson
def fuelCharge (x : InspectionCharges) : FuelCharges :=
  let dye := x.dyeClass && (x.knownTaxableSale || x.taxableUseKnownDye ||
    x.willfulAlteration || x.knownAlterationTaxableSale)
  let s := x.security
  let limited := dye && x.chemicalFinding && x.personalDyePenaltiesSinceEnactment ≥ 2
  ⟨if dye then Preparers.fuelDollars false x.priorDyePenalties x.gallons else 0,
   (s.unitTampered.map (Preparers.fuelDollars true 0)).sum,
   1000*(s.missingStandards+s.uncorrectedDaysAfterActualOrConstructiveKnowledge),
   if x.refusalCause then 0 else 1000*x.refusals,
   displayCharges x.priorDisplayPenalties x.affectedVesselsInSuccessiveMonths,
   10000*x.continuingDays.length+1000*x.continuingDays.sum,10000*(x.knownResaleFailures+x.knownRetailOffers),
   10000*(x.unexcusedAbsentReports+x.unexcusedIncorrectReports),limited,
   !limited || x.fraudOrAnalysisMistake || x.mathClaim⟩
def assessInspection (x : InspectionCharges) := some (fuelCharge x)
def displayRepeat : InspectionCharges :=
  {dyeClass := true, taxableUseKnownDye := true, gallons := 201, priorDyePenalties := 1,
   affectedVesselsInSuccessiveMonths := [[1,1,2],[2]], continuingDays := [5]}
theorem display_prior_month_multiplier :
    (fuelCharge displayRepeat).registrationDisplay = 2500 ∧
    displayCharges 0 [[1,2,3]] = 1500 ∧ displayCharges 2 [[1,2,3]] = 4500 ∧
    (fuelCharge displayRepeat).dye = 2010 := by decide +kernel

def dyedTaxChargeRows (x : InspectionCharges) : TradeRows :=
  let v := fuelCharge x
  let ok (b : Bool) := traceIf b "Applicable finding"
  let dyed := v.dye > 0

  [[valueIf dyed v.dye],
   [ok x.knownTaxableSale],
   [ok x.taxableUseKnownDye],
   [ok x.willfulAlteration],
   [ok x.knownAlterationTaxableSale],
   [valueIf dyed v.dye],
   [valueIf dyed v.dye],
   [valueIf dyed 1000],
   [valueIf dyed (10*x.gallons)],
   [valueIf dyed (1000*(1+x.priorDyePenalties))],
   [ok x.dyeClass],
   [ok x.dyeClass],
   [checkIf x.dyeClass "§4082(b)"],
   [traceIf (dyed && x.willfulOfficer) "Joint and several"],
   [traceIf v.reviewLimited "Restricted administrative review"],
   [ok (v.reviewLimited && x.fraudOrAnalysisMistake)],
   [ok (v.reviewLimited && x.mathClaim)]]

def inspectionRefusalRows (x : InspectionCharges) : TradeRows :=
  let v := fuelCharge x
  let s := x.security
  let ok (b : Bool) := traceIf b "Applicable finding"
  let joint (b : Bool) := traceIf (b && (s.culpableParticipants || s.affiliatedParent)) "Joint and several"

  [[valueIf true v.refusal],
   [joint (v.refusal > 0)],
   [joint (v.refusal > 0)],
   [ok x.refusalCause]]

def displayFailuresRows (x : InspectionCharges) : TradeRows :=
  let v := fuelCharge x

  [[valueIf true v.registrationDisplay],
   [countIf true x.priorDisplayPenalties],
   [checkIf true "Unexcused vessel-months only"]]

def registrationDaysRows (x : InspectionCharges) : TradeRows :=
  let v := fuelCharge x

  [[valueIf true v.registration],
   [valueIf true v.registration],
   [valueIf true (10000*x.continuingDays.length)],
   [valueIf true (1000*x.continuingDays.sum)],
   [checkIf true "Omit failures excused for reasonable cause"]]

def facilityReportingRows (x : InspectionCharges) : TradeRows :=
  let v := fuelCharge x

  [[valueIf true v.reports],
   [valueIf true v.reports],
   [countIf true x.unexcusedAbsentReports],
   [countIf true x.unexcusedIncorrectReports],
   [checkIf true "Reasonable cause excluded"]]

def systemPenaltyRows (x : InspectionCharges) : TradeRows :=
  let v := fuelCharge x
  let s := x.security
  let joint (b : Bool) := traceIf (b && (s.culpableParticipants || s.affiliatedParent)) "Joint and several"

  [[valueIf true v.systemIncidents],
   [valueIf true v.systemDefaults],
   [valueIf true (v.systemIncidents+v.systemDefaults)],
   [valueIf true v.systemIncidents],
   [valueIf (!s.unitTampered.isEmpty) 25000],
   [countIf true s.unitTampered.sum],
   [valueIf true (1000*s.missingStandards)],
   [valueIf true (1000*s.missingStandards)],
   [valueIf true (1000*s.uncorrectedDaysAfterActualOrConstructiveKnowledge)],
   [joint (v.systemIncidents+v.systemDefaults > 0)],
   [joint (v.systemIncidents+v.systemDefaults > 0)]]

def fuelComplianceRows (x : InspectionCharges) : TradeRows :=


  [[valueIf true (10000*x.knownResaleFailures)],
   [valueIf true (10000*x.knownRetailOffers)]]

def fuelAssessmentCalcRule (k : String) (x : InspectionCharges) : Option (Resolution FuelCharges) := do
  guard (["US:6715","US:6717","US:6718","US:6719","US:6725","US:6715A","US:6720A"].contains k)
  let r ← assessInspection x
  return .onlyWhen true r r

theorem fuelAssessmentCalc_exact (k : String) (x : InspectionCharges) (r : FuelCharges) :
    resolve (fuelAssessmentCalcRule k) x = some r ↔ permits (fuelAssessmentCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FuelAssessmentQuestion where
  | dyedTaxCharge (facts : InspectionCharges)
  | inspectionRefusal (facts : InspectionCharges)
  | displayFailures (facts : InspectionCharges)
  | registrationDays (facts : InspectionCharges)
  | facilityReporting (facts : InspectionCharges)
  | systemPenalty (facts : InspectionCharges)
  | fuelCompliance (facts : InspectionCharges)
  deriving Repr, ToJson, FromJson

def fuelAssessmentPlan : FuelAssessmentQuestion → Plan TradeEffect
  | .dyedTaxCharge x => ⟨"US:6715",dyedTaxChargeRows x⟩
  | .inspectionRefusal x => ⟨"US:6717",inspectionRefusalRows x⟩
  | .displayFailures x => ⟨"US:6718",displayFailuresRows x⟩
  | .registrationDays x => ⟨"US:6719",registrationDaysRows x⟩
  | .facilityReporting x => ⟨"US:6725",facilityReportingRows x⟩
  | .systemPenalty x => ⟨"US:6715A",systemPenaltyRows x⟩
  | .fuelCompliance x => ⟨"US:6720A",fuelComplianceRows x⟩

abbrev fuelAssessmentRule := readPlan fuelAssessmentPlan
theorem fuelAssessment_cases (k : String) (x : FuelAssessmentQuestion) (v : Judgments TradeEffect) :
    resolve (fuelAssessmentRule k) x = some v ↔ permits (fuelAssessmentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
