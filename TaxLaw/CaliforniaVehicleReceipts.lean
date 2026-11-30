import TaxLaw.MarketEntries
import TaxLaw.MotorAllocations
import TaxLaw.RoadImprovement
import TaxLaw.VehicleAdValoremAndHousehold

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace CityDemographicSubmissions
deriving instance Repr, ToJson, FromJson for LicenseFees.IncorporatedCity
end CityDemographicSubmissions

structure MotorTreasuryPeriod where
  filingDate : California.Date := ⟨2025,1,1⟩
  estimateCompletion : Option California.Date := none
  estimateFiled : Option California.Date := none
  certificationReceived : Option California.Date := none
  fees : Nat := 0
  registrationAndWeight : Nat := 0
  penalties : Nat := 0
  allocatedPrior : Nat := 0
  allFeesPrior : Nat := 0
  availableOther : Nat := 0
  complianceFiscal : Nat := 0
  populationCounty : Nat := 0
  countiesResidents : Nat := 0
  certifiedResidents : Nat := 0
  citiesResidents : Nat := 0
  enforcement : Nat := 0
  refund : Nat := 0
  pooledReserve : Nat := 0
  improvementRevenue : Nat := 0
  improvementExpenses : Nat := 0
  inflationDollars : Nat := 0
  lastOrange : Nat := 0
  lastRevenue : Nat := 0
  priorRevenue : Nat := 0
  baseRevenue : Nat := 0
  basePopulation : Nat := 0
  actualCityTotals : Nat := 0
  qualifiedAnnexed : Nat := 0
  certifiedIncrement : Nat := 0
  unallocatedFinal : Nat := 0
  cityHundredthsTotal : Nat := 0
  localCityLoss : Nat := 0
  statewideCityLoss : Nat := 0
  localCountyLoss : Nat := 0
  statewideCountyLoss : Nat := 0
  fiscal2003Eligible : Nat := 0
  actual2003Deposit : Nat := 0
  estimatedPopulation : Nat := 0
  requestedFee : Nat := 0
  actualExpense : Nat := 0
  certifiedCHP : Nat := 0
  localAllocation : Nat := 0
  januaryInterest : Nat := 0
  julyInterest : Nat := 0
  julyRedemption : Nat := 0
  bondProgram : Nat := 0
  firstPledges : Nat := 0
  feeAccount : Nat := 0
  growthAccount : Nat := 0
  otherLiens : Nat := 0
  commercialBalance : Nat := 0
  unfundedOffsets : Nat := 0
  requiredGapTransfers : Nat := 0
  priorGapAppropriations : Nat := 0
  localGapBeforeReimbursement : Nat := 0
  localAllocatedAlready : Nat := 0
  earlierGapTransferAuthorized : Bool := false
  annualCertificationUnused : Bool := false
  proper2227OptOut : Bool := false
  departmentApproved : Bool := false
  limitsHousingConstruction : Bool := false
  housingElementMissing : Bool := false
  cityOrDualRecipient : Bool := false
  countyRecipient : Bool := false
  directRapidTransit : Bool := false
  publicRapidTransitContribution : Bool := false
  city : Option LicenseFees.IncorporatedCity := none
  deriving Repr, FromJson, ToJson

structure VehicleTaxDeposits where
  fiscal : Nat
  basisPoints : Nat
  fallback : Bool
  penaltyShare : Nat
  motorAccount : Nat
  localAccount : Nat
  enforcement : Nat
  available : Nat
  complianceExcess : Nat
  cityCompliance : Nat
  countyCompliance : Nat
  patrol : (Nat × Nat × Nat)
  pop : Option Nat
  perCapita : (Nat × Nat)
  orangeAnnual : Nat
  citySupplement : Nat
  residualCityShare : Nat
  city1993 : Nat
  county1993 : Nat
  earliest : Option California.Date
  latest : Option California.Date
  estimateAccepted : Bool
  effective : Option California.Date
  commercialShares : List Nat
  commercialDraw : Nat
  commercialRemainder : Nat
  transit : Option (Nat × Nat × Nat × Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def apportionVehicleFees (x : MotorTreasuryPeriod) : VehicleTaxDeposits :=
  let f := if x.filingDate.month ≥ 7 then x.filingDate.year else x.filingDate.year-1
  let historical := f ≥ 2004 && f < 2011
  let ordinary := x.fees + x.registrationAndWeight
  let fallback := ordinary == 0
  let part := if fallback then DRD.ratio x.allocatedPrior x.allFeesPrior x.penalties
    else DRD.ratio x.fees ordinary x.penalties
  let rate := LicenseFees.localFundBasis x.filingDate
  let receipts := x.fees+part
  let shared := DRD.ratio rate 10000 receipts
  let enforcement := if f == 2011 then 25000000 else x.enforcement
  let available := receipts-shared+x.availableOther-x.refund-enforcement-x.pooledReserve
  let excess := if f ≥ 2004 then x.complianceFiscal - 14000000 else 0
  let city := x.city.filter fun _ => !x.limitsHousingConstruction && !x.housingElementMissing
  let pop := city.bind LicenseFees.populationHundredths
  let unit := (50*x.lastRevenue*x.basePopulation,x.baseRevenue*x.actualCityTotals)
  let localCount := if city.any (fun p => p.formed.stamp > 20040805 && p.fromUnincorporated) then pop.getD 0
       else if city.any (fun p => p.formed.stamp < 20040805) then x.qualifiedAnnexed*100 else 0
  let requested := x.annualCertificationUnused && x.departmentApproved && !x.proper2227OptOut &&
     x.estimatedPopulation > x.certifiedResidents
  let beginDate := (x.estimateCompletion.filter fun t => requested && t.valid).map (California.Statute.plusDays 25)
  let endDate := beginDate.map (California.Statute.plusDays 5)
  let filed := x.estimateFiled.any fun d => d.valid && beginDate.any (fun t => t.stamp ≤ d.stamp) &&
        endDate.any (fun t => d.stamp ≤ t.stamp)
  let operative := x.certificationReceived.bind fun t => do
    guard (filed && t.valid && x.estimateFiled.any (fun d => d.stamp ≤ t.stamp))
    return (if t.month == 12 then ⟨t.year+1,1,1⟩ else ⟨t.year,t.month+1,1⟩ : California.Date)
  let liens := if x.filingDate.stamp < 20011231 then [] else
      [x.firstPledges, if x.filingDate.stamp < 20100701 then x.feeAccount else 0,x.growthAccount,x.otherLiens]
  { fiscal := f
    basisPoints := rate
    fallback := fallback
    penaltyShare := part
    motorAccount := receipts-shared
    localAccount := shared
    enforcement := enforcement
    available := available
    complianceExcess := excess
    cityCompliance := DRD.ratio x.certifiedResidents (2*x.citiesResidents) excess
    countyCompliance := DRD.ratio x.populationCounty (2*x.countiesResidents) excess
    patrol := LicenseFees.chpBalance x.localAllocation x.certifiedCHP
    pop := pop
    perCapita := unit
    orangeAnnual := if !historical then 0 else if f == 2004 then 54000000 else DRD.ratio x.lastRevenue x.priorRevenue x.lastOrange
    citySupplement := if historical then DRD.ratio unit.1 (100*unit.2) localCount else 0
    residualCityShare := if historical then DRD.ratio (pop.getD 0) x.cityHundredthsTotal x.unallocatedFinal else 0
    city1993 := if f == 1993 then DRD.ratio x.localCityLoss x.statewideCityLoss 90000000 else 0
    county1993 := if f == 1993 then DRD.ratio x.localCountyLoss x.statewideCountyLoss 40000000 else 0
    earliest := beginDate
    latest := endDate
    estimateAccepted := filed
    effective := operative
    commercialShares := liens
    commercialDraw := liens.sum
    commercialRemainder := x.commercialBalance-liens.sum
    transit := LicenseFees.appropriations f (x.improvementRevenue-x.improvementExpenses) x.inflationDollars }

def applyApportionVehicleFees (x : MotorTreasuryPeriod) := some (apportionVehicleFees x)
def monthlyLicenseDeposit (start : Nat) : MotorTreasuryPeriod :=
  {filingDate := ⟨start,7,1⟩,fees := 1000000000,complianceFiscal := 16000000,
   populationCounty := 500000,countiesResidents := 40000000,feeAccount := 9000,
   improvementRevenue := 700000000,improvementExpenses := 50000000}

theorem local_vehicle_release :
    (apportionVehicleFees (monthlyLicenseDeposit 2011)).available = 226000000 ∧
    (apportionVehicleFees (monthlyLicenseDeposit 2025)).countyCompliance = 12500 ∧
    (apportionVehicleFees (monthlyLicenseDeposit 2017)).transit.map Prod.fst = some 6 ∧
    (apportionVehicleFees (monthlyLicenseDeposit 2018)).transit.map Prod.fst = some 12 := by decide +kernel

def motorRevenue11001Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true v.motorAccount],
   [traceIf true "Transportation Tax Fund, Motor Vehicle License Fee Account"],
   [val (!v.fallback) v.penaltyShare],
   [val v.fallback v.penaltyShare]]

def motorRevenue11003Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true v.enforcement],
   [val (v.fiscal == 2011) 25000000]]

def motorRevenue11004Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let bond (i : Nat) := ok (x.bondProgram == i)

  [[dateIf true ⟨v.fiscal,12,1⟩, val true x.januaryInterest],
   [bond 0],
   [bond 1],
   [bond 2],
   [bond 3],
   [dateIf true ⟨v.fiscal+1,6,1⟩, val true (x.julyInterest+x.julyRedemption)]]

def motorRevenue11005Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let old := v.fiscal ≥ 2004 && v.fiscal < 2011
  let current := decide (v.fiscal ≥ 2011)
  let recent := x.city.any (fun p => p.formed.stamp > 20040805 && p.fromUnincorporated)
  let newCity := recent && old
  let earlier := old && x.city.any (fun p => p.formed.stamp < 20040805)
  let population (b : Bool) := ratioIf (b && v.pop.isSome) (v.pop.getD 0) 100

  [[val true v.available],
   [val current v.available],
   [ok old],
   [val old v.orangeAnnual],
   [val old x.certifiedIncrement],
   [val newCity v.citySupplement],
   [ratioIf old v.perCapita.1 v.perCapita.2],
   [ratioIf old (50*x.lastRevenue) x.baseRevenue],
   [val old 50],
   [ratioIf old x.lastRevenue x.baseRevenue],
   [ratioIf old x.actualCityTotals x.basePopulation],
   [population newCity],
   [val earlier v.citySupplement],
   [ratioIf old v.perCapita.1 v.perCapita.2],
   [ratioIf old (50*x.lastRevenue) x.baseRevenue],
   [val old 50],
   [ratioIf old x.lastRevenue x.baseRevenue],
   [ratioIf old x.actualCityTotals x.basePopulation],
   [countIf earlier x.qualifiedAnnexed],
   [val old v.residualCityShare]]

def motorRevenue11006Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let val (b : Bool) (n : Nat) := valueIf b n
  let commerce := decide (x.filingDate.stamp ≥ 20011231)

  [[val commerce v.commercialDraw],
   [val commerce (v.commercialShares[0]?.getD 0)],
   [val commerce (v.commercialShares[1]?.getD 0)],
   [val commerce (v.commercialShares[2]?.getD 0)],
   [val commerce (v.commercialShares[3]?.getD 0)],
   [val commerce v.commercialRemainder],
   [traceIf commerce "Preserve priority of encumbered allocations"],
   [val (x.filingDate.stamp ≥ 20100701) x.feeAccount]]

def motorRevenue11053Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true (x.improvementRevenue-x.improvementExpenses)],
   [fractionProjection v.transit (fun t => (Int.ofNat (t.2.1+t.2.2.1),100*t.1))],
   [fractionProjection v.transit (fun t => (Int.ofNat t.2.2.2.1,100*t.1))],
   [centProjection v.transit (·.2.2.2.2)]]

def motorRevenue10754_11Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[dateIf true ⟨2006,8,15⟩, val true (x.unfundedOffsets+x.requiredGapTransfers-x.priorGapAppropriations)],
   [ok x.earlierGapTransferAuthorized],
   [val true (x.localGapBeforeReimbursement-x.localAllocatedAlready)],
   [dateIf true ⟨2004,7,1⟩]]

def motorRevenue11001_5Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let val (b : Bool) (n : Nat) := valueIf b n
  let old := v.fiscal ≥ 2004 && v.fiscal < 2011
  let current := decide (v.fiscal ≥ 2011)

  [[val true v.localAccount],
   [val old v.orangeAnnual],
   [val current v.available],
   [val (v.basisPoints == 2807) v.localAccount],
   [val true x.complianceFiscal],
   [val true v.cityCompliance],
   [countIf true x.certifiedResidents],
   [val true v.countyCompliance],
   [val true v.complianceExcess],
   [val (v.basisPoints == 2572) v.localAccount],
   [dateIf true ⟨2004,3,1⟩],
   [dateIf true ⟨2004,3,1⟩],
   [valueIf (v.fiscal == 2003) (Int.ofNat (DRD.ratio 2433 10000 x.fiscal2003Eligible) - Int.ofNat x.actual2003Deposit)],
   [traceIf true "Preserve preexisting pledges and liens"]]

def motorRevenue11004_5Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true v.patrol.1],
   [val true v.patrol.2.2]]

def motorRevenue11005_1Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.cityOrDualRecipient],
   [ok (x.cityOrDualRecipient && x.directRapidTransit)],
   [ok (x.cityOrDualRecipient && x.publicRapidTransitContribution)],
   [ok (x.countyRecipient && x.publicRapidTransitContribution)]]

def motorRevenue11005_3Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let recent := x.city.any (fun p => p.formed.stamp > 20040805 && p.fromUnincorporated)
  let eligible (shorter : Bool) := x.city.any (fun t => t.formed.year ≥ 1987 && t.formed.stamp < 20040805 && t.appliedAfter1990 == shorter && t.elapsedFullFiscalYears < (if shorter then 7 else 10))
  let population (b : Bool) := ratioIf (b && v.pop.isSome) (v.pop.getD 0) 100

  [[population (eligible false)],
   [num (x.city.map (fun z => 3*z.votersAtIncorporation))],
   [num (x.city.map (fun z => z.actual))],
   [population (eligible true)],
   [num (x.city.map (fun z => 3*z.votersAtIncorporation))],
   [num (x.city.map (fun z => z.actual))],
   [population recent],
   [population (recent && x.city.any (fun t => LicenseFees.cityPct t.elapsedMonths == 150))],
   [population (recent && x.city.any (fun t => LicenseFees.cityPct t.elapsedMonths == 140))],
   [population (recent && x.city.any (fun t => LicenseFees.cityPct t.elapsedMonths == 130))],
   [population (recent && x.city.any (fun t => LicenseFees.cityPct t.elapsedMonths == 120))],
   [population (recent && x.city.any (fun t => LicenseFees.cityPct t.elapsedMonths == 110))],
   [population (recent && x.city.any (fun t => LicenseFees.cityPct t.elapsedMonths == 100))],
   [num (x.city.map (fun z => z.actual))],
   [num (x.city.map (fun z => z.additionalAnnexation))],
   [population (!recent && !eligible true && !eligible false)],
   [ok (x.city.any (fun z => !z.amendmentsApply))],
   [ok x.limitsHousingConstruction],
   [ok x.housingElementMissing],
   [dateIf true ⟨1991,7,1⟩]]

def motorRevenue11005_4Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok (v.fiscal == 1993)],
   [val (v.fiscal == 1993) v.city1993],
   [val (v.fiscal == 1993) v.county1993]]

def motorRevenue11005_6Rows (x : MotorTreasuryPeriod) : TradeRows :=
  let v := apportionVehicleFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.earliest,day v.latest],
   [countIf v.estimateAccepted x.estimatedPopulation],
   [day v.effective],
   [val v.estimateAccepted (min x.requestedFee x.actualExpense)],
   [ok x.proper2227OptOut]]

def motorFeeDistributionsCalcRule (k : String) (x : MotorTreasuryPeriod) : Option (Resolution VehicleTaxDeposits) := do
  guard (["CA:11001@RTC11001.19841231","CA:11003@RTC11003.2011358","CA:11004@RTC11004.1949237","CA:11005@RTC11005.201636622","CA:11006@RTC11006.201071955","CA:11053@RTC11053.201892189","CA:10754.11@RTC10754.11.200461011","CA:11001.5@RTC11001.5.201929136","CA:11004.5@RTC11004.5.19593","CA:11005.1@RTC11005.1.19631852","CA:11005.3@RTC11005.3.201636623","CA:11005.4@RTC11005.4.19936817","CA:11005.6@RTC11005.6.201929137"].contains k)
  let r ← applyApportionVehicleFees x
  return .onlyWhen true r r

theorem motorFeeDistributionsCalc_exact (k : String) (x : MotorTreasuryPeriod) (r : VehicleTaxDeposits) :
    resolve (motorFeeDistributionsCalcRule k) x = some r ↔ permits (motorFeeDistributionsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MotorFeeDistributionsQuestion where
  | motorRevenue11001 (facts : MotorTreasuryPeriod)
  | motorRevenue11003 (facts : MotorTreasuryPeriod)
  | motorRevenue11004 (facts : MotorTreasuryPeriod)
  | motorRevenue11005 (facts : MotorTreasuryPeriod)
  | motorRevenue11006 (facts : MotorTreasuryPeriod)
  | motorRevenue11053 (facts : MotorTreasuryPeriod)
  | motorRevenue10754_11 (facts : MotorTreasuryPeriod)
  | motorRevenue11001_5 (facts : MotorTreasuryPeriod)
  | motorRevenue11004_5 (facts : MotorTreasuryPeriod)
  | motorRevenue11005_1 (facts : MotorTreasuryPeriod)
  | motorRevenue11005_3 (facts : MotorTreasuryPeriod)
  | motorRevenue11005_4 (facts : MotorTreasuryPeriod)
  | motorRevenue11005_6 (facts : MotorTreasuryPeriod)
  deriving Repr, ToJson, FromJson

def motorFeeDistributionsPlan : MotorFeeDistributionsQuestion → Plan TradeEffect
  | .motorRevenue11001 x => ⟨"CA:11001@RTC11001.19841231",motorRevenue11001Rows x⟩
  | .motorRevenue11003 x => ⟨"CA:11003@RTC11003.2011358",motorRevenue11003Rows x⟩
  | .motorRevenue11004 x => ⟨"CA:11004@RTC11004.1949237",motorRevenue11004Rows x⟩
  | .motorRevenue11005 x => ⟨"CA:11005@RTC11005.201636622",motorRevenue11005Rows x⟩
  | .motorRevenue11006 x => ⟨"CA:11006@RTC11006.201071955",motorRevenue11006Rows x⟩
  | .motorRevenue11053 x => ⟨"CA:11053@RTC11053.201892189",motorRevenue11053Rows x⟩
  | .motorRevenue10754_11 x => ⟨"CA:10754.11@RTC10754.11.200461011",motorRevenue10754_11Rows x⟩
  | .motorRevenue11001_5 x => ⟨"CA:11001.5@RTC11001.5.201929136",motorRevenue11001_5Rows x⟩
  | .motorRevenue11004_5 x => ⟨"CA:11004.5@RTC11004.5.19593",motorRevenue11004_5Rows x⟩
  | .motorRevenue11005_1 x => ⟨"CA:11005.1@RTC11005.1.19631852",motorRevenue11005_1Rows x⟩
  | .motorRevenue11005_3 x => ⟨"CA:11005.3@RTC11005.3.201636623",motorRevenue11005_3Rows x⟩
  | .motorRevenue11005_4 x => ⟨"CA:11005.4@RTC11005.4.19936817",motorRevenue11005_4Rows x⟩
  | .motorRevenue11005_6 x => ⟨"CA:11005.6@RTC11005.6.201929137",motorRevenue11005_6Rows x⟩

abbrev motorFeeDistributionsRule := readPlan motorFeeDistributionsPlan
theorem motorFeeDistributions_cases (k : String) (x : MotorFeeDistributionsQuestion) (v : Judgments TradeEffect) :
    resolve (motorFeeDistributionsRule k) x = some v ↔ permits (motorFeeDistributionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
