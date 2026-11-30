import TaxLaw.MarketEntries
import TaxLaw.CaliforniaExciseDistribution

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PreventionPurpose where
  | education | diseaseResearch | needyCare | publicResources | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExciseTreasuryData where
  paidSticks : Nat := 0
  baseReceiptsOther : Nat := 0
  penalty30474 : Nat := 0
  baseRefunds : Nat := 0
  surtaxOther : Nat := 0
  surtaxReturnsCosts : Nat := 0
  childrenOther : Nat := 0
  healthcareOther : Nat := 0
  healthcareRefunds : Nat := 0
  surtaxLoss : Nat := 0
  cancerLoss : Nat := 0
  childrenLoss : Nat := 0
  generalLoss : Nat := 0
  salesLoss : Nat := 0
  agencyCosts : Nat := 0
  auditorCosts : Nat := 0
  reductionBP : Nat := 0
  grantAdministrative : Nat := 0
  grantReceived : Nat := 0
  pooledRateBP : Nat := 0
  unencumbered : Nat := 0
  currentPopulation : Nat := 0
  newPopulation : Nat := 0
  reasonableCharge : Nat := 0
  actualCost : Nat := 0
  emergencyDays : Nat := 0
  auditMonths : Nat := 0
  specialtyIndex : Nat := 0
  annualDetermination : Bool := false
  controllerDates : Bool := false
  approvedBudget : Bool := false
  federalMatch : Bool := false
  licensedHospital : Bool := false
  unpaidTreatment : Bool := false
  privateOrFullyFederal : Bool := false
  expiredAppropriation : Bool := false
  approvedUse : Bool := false
  generalLoanAuthorized : Bool := false
  interferes : Bool := false
  healthcareProgram : Bool := false
  supplements : Bool := false
  researchPriorities : Bool := false
  peerReviewed : Bool := false
  locatedCalifornia : Bool := false
  performedCalifornia : Bool := false
  independentFinancialAudit : Bool := false
  reviewsCosts : Bool := false
  publicAudit : Bool := false
  annualAgencies : Bool := false
  fraudOversight : Bool := false
  educationOversight : Bool := false
  accredited : Bool := false
  underserved : Bool := false
  specialtyShortage : Bool := false
  needsBasedDental : Bool := false
  regulationLimits : Bool := false
  screening : Bool := false
  referral : Bool := false
  positiveSupport : Bool := false
  outreach : Bool := false
  underinsured : Bool := false
  localCoordination : Bool := false
  federalAuthority : Bool := false
  analogUnavailable : Bool := false
  filmRateLimit : Bool := false
  allRecipients : Bool := false
  consultedPrograms : Bool := false
  appointedPanel : Bool := false
  preservesConfidentiality : Bool := false
  permittedDisclosure : Bool := false
  administrativeProcedure : Bool := false
  authorizedContract : Bool := false
  fiscalIntermediary : Bool := false
  separateBillingNoFederalClaim : Bool := false
  cityApplied : Bool := false
  validCertifiedByFinance : Bool := false
  estimate2227 : Bool := false
  asOf : California.Date := ⟨2025,1,1⟩
  cityCertificate : Option California.Date := none
  annualReport : Option California.Date := none
  serviceDate : Option California.Date := none
  loanDay : Option California.Date := none
  programData : List Nat := []
  purpose : PreventionPurpose := .other

  deriving Repr, FromJson, ToJson

structure ExciseAllocations where
  generalUnits : Nat
  generalTransferUnits : Nat
  transferDay : California.Date
  cancerUnits : Nat
  surtaxUnits : Nat
  surtaxMillionths : List Nat
  surtaxUse : Bool
  childrenUnits : Nat
  loanRateParts100000 : Option Nat
  healthUnits : Nat
  fundTransfersUnits : Nat
  salesTransfersUnits : Nat
  adminUnits : Nat
  auditUnits : Nat
  priorityGrantUnits : List Nat
  asYetUnfundedUnits : Nat
  residualUnits : Nat
  healthSharesParts100Million : List Nat
  grantAdminWithinLimit : Bool
  researchGrant : Bool
  auditMet : Bool
  earlyCareProgram : Bool
  dataComplete : Bool
  reportTimely : Bool
  estimateDate : Option California.Date
  cityCost : Nat
  deriving Repr, DecidableEq, ToJson

def allocateExciseTrusts (x : ExciseTreasuryData) : ExciseAllocations :=
  let n := if x.asOf.valid2025 then x.paidSticks else 0
  let toUnits (dollars : Nat) := 10000*dollars
  let loss (dollars : Nat) := if x.annualDetermination then toUnits dollars else 0
  let cure := loss (x.surtaxLoss+x.cancerLoss+x.childrenLoss+x.generalLoss)
  let healthcare := n*1000+toUnits x.healthcareOther-toUnits x.healthcareRefunds
  let admin := min (toUnits x.agencyCosts) ((healthcare-cure)/20)
  let audit := toUnits (min 400000 x.auditorCosts)
  let decline := if x.annualDetermination && x.asOf.stamp ≥ 20181109 then x.reductionBP else 0
  let grants := [40000000,30000000,30000000,6000000,6000000,6000000].map
    (fun k => k*(10000-decline))
  let charges := cure+loss x.salesLoss+admin+audit+grants.sum
  let balance := healthcare-charges
  let surtax := n*125+toUnits x.surtaxOther+loss x.surtaxLoss-toUnits x.surtaxReturnsCosts
  let cancer := n*10+loss x.cancerLoss
  let general := n*50+toUnits x.baseReceiptsOther+loss x.generalLoss
  let needy := x.unpaidTreatment && !x.privateOrFullyFederal
  let grant := x.supplements && x.peerReviewed && x.researchPriorities &&
    x.locatedCalifornia && x.performedCalifornia
  let qualified := x.approvedBudget && match x.purpose with
    | .education | .diseaseResearch => !x.federalMatch
    | .needyCare => needy
    | .publicResources => true
    | .other => false
  let data := (List.range 8).all (fun k => x.programData.contains (k+1))
  let deadline : California.Date := ⟨x.asOf.year,2,28⟩
  { generalUnits := general
    generalTransferUnits := general-toUnits x.baseRefunds
    transferDay := Procedure.monthEndAfter x.asOf 0
    cancerUnits := cancer
    surtaxUnits := surtax
    surtaxMillionths := Stamped.surtaxShares surtax
    surtaxUse := qualified
    childrenUnits := 250*n+toUnits x.childrenOther+loss x.childrenLoss
    loanRateParts100000 := if x.generalLoanAuthorized && !x.interferes && x.loanDay.any (·.valid) then some (11*x.pooledRateBP) else none
    healthUnits := healthcare
    fundTransfersUnits := cure
    salesTransfersUnits := loss x.salesLoss
    adminUnits := admin
    auditUnits := audit
    priorityGrantUnits := grants
    asYetUnfundedUnits := charges-healthcare
    residualUnits := balance
    healthSharesParts100Million := Stamped.healthcareShares balance
    grantAdminWithinLimit := 20*x.grantAdministrative ≤ x.grantReceived
    researchGrant := grant
    auditMet := x.independentFinancialAudit && x.reviewsCosts && x.auditMonths ≤ 24 && x.publicAudit && x.annualAgencies
    earlyCareProgram := x.screening && x.referral && x.positiveSupport && x.outreach && x.underinsured && x.localCoordination
    dataComplete := data
    reportTimely := data && x.allRecipients && x.annualReport.any (fun d => d.valid && d.year == deadline.year && d.stamp ≤ deadline.stamp)
    estimateDate := (x.cityCertificate.filter fun d => d.valid && x.validCertifiedByFinance && x.newPopulation > x.currentPopulation).map (fun d => Procedure.months {d with day := 1} 1)
    cityCost := if x.cityApplied then min x.reasonableCharge x.actualCost else 0 }

def applyAllocateExciseTrusts (x : ExciseTreasuryData) := some (allocateExciseTrusts x)
def allocateSticks (count : Nat) : ExciseTreasuryData :=
  {asOf := ⟨2025,5,31⟩, paidSticks := count, approvedBudget := true,
   annualDetermination := true, surtaxLoss := 5000000, salesLoss := 5000000,
   agencyCosts := 20000000, auditorCosts := 500000}

theorem tobacco_priorities :
    (allocateExciseTrusts (allocateSticks 2000000000)).adminUnits = 97500000000 ∧
    (allocateExciseTrusts (allocateSticks 2000000000)).residualUnits = 618500000000 ∧
    (allocateExciseTrusts (allocateSticks 2000000000)).cancerUnits = 20000000000 := by decide +kernel

theorem healthcare_all_allocated (x : ExciseTreasuryData) :
    (allocateExciseTrusts x).healthSharesParts100Million.sum =
      10000*(allocateExciseTrusts x).residualUnits := by
  change (Stamped.healthcareShares (allocateExciseTrusts x).residualUnits).sum = _
  simp only [Stamped.healthcareShares,List.sum_cons,List.sum_nil]
  omega

def tobaccoFund30122Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000
  let taxShare (k : Nat) := ratioIf valid (v.surtaxMillionths[k]?.getD 0) 1000000
  let spend (p : PreventionPurpose) := ok (v.surtaxUse && x.purpose == p)

  [[flow v.surtaxUnits],
   [spend .education],
   [spend .diseaseResearch],
   [spend .needyCare],
   [spend .publicResources],
   [countIf true v.surtaxMillionths.length],
   [spend .education],
   [ok (v.surtaxUse && x.purpose == .needyCare && x.licensedHospital)],
   [spend .needyCare],
   [spend .diseaseResearch],
   [taxShare 4],
   [ratioIf valid (Int.ofNat (v.surtaxMillionths[4]?.getD 0)) 2000000],
   [ratioIf valid (Int.ofNat (v.surtaxMillionths[4]?.getD 0)) 2000000],
   [ok (x.approvedBudget && x.purpose != .other)]]

def tobaccoFund30124Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let val (b : Bool) (n : Nat) := valueIf b n
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000
  let taxShare (k : Nat) := ratioIf valid (v.surtaxMillionths[k]?.getD 0) 1000000

  [[flow v.surtaxUnits],
   [ratioIf valid v.surtaxMillionths.sum 1000000],
   [taxShare 0],
   [taxShare 1],
   [taxShare 2],
   [taxShare 3],
   [taxShare 4],
   [taxShare 5],
   [val x.expiredAppropriation x.unencumbered],
   [dateIf true ⟨1996,7,1⟩]]

def tobaccoFund30461Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let val (b : Bool) (n : Nat) := valueIf b n
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000

  [[flow v.generalUnits],
   [val valid x.penalty30474]]

def tobaccoFund30462Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000

  [[ok x.approvedBudget],
   [val valid x.baseRefunds],
   [flow v.generalTransferUnits, dateIf valid v.transferDay],
   [traceIf valid "Local distribution privilege tax precluded"]]

def tobaccoFund30130_53Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000

  [[flow v.healthUnits],
   [traceIf valid "Healthcare, Research and Prevention"],
   [val valid x.healthcareRefunds],
   [ok x.approvedUse],
   [traceIf valid "Outside General Fund constitutional revenue"]]

def tobaccoFund30130_54Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000
  let applied := x.annualDetermination

  [[ok applied],
   [ok applied],
   [flow v.fundTransfersUnits],
   [ok applied],
   [flow v.salesTransfersUnits],
   [ok x.controllerDates]]

def tobaccoFund30130_55Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000
  let healthShare (k : Nat) := ratioIf valid (v.healthSharesParts100Million[k]?.getD 0) 100000000

  [[flow v.healthUnits],
   [flow v.residualUnits, flow v.asYetUnfundedUnits],
   [healthShare 0, ok (x.healthcareProgram && x.supplements)],
   [ratioIf x.supplements (13*v.residualUnits) 1000000],
   [healthShare 1],
   [healthShare 2],
   [healthShare 3, ok v.researchGrant],
   [ok x.researchPriorities],
   [ok x.peerReviewed],
   [ok x.locatedCalifornia],
   [ok x.performedCalifornia],
   [ok x.supplements]]

def tobaccoFund30130_56Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.auditMet],
   [ok x.annualAgencies],
   [ok (x.independentFinancialAudit && x.reviewsCosts && x.auditMonths ≤ 24)],
   [ok x.publicAudit],
   [ok x.annualAgencies],
   [ok x.fraudOversight],
   [ok x.educationOversight]]

def tobaccoFund30130_57Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000
  let fixed (k : Nat) := flow (v.priorityGrantUnits[k]?.getD 0)
  let applied := x.annualDetermination

  [[ok v.grantAdminWithinLimit],
   [flow v.adminUnits],
   [flow v.auditUnits],
   [fixed 0],
   [ok (x.specialtyIndex ≥ 1 && x.specialtyIndex ≤ 4)],
   [ok x.underserved],
   [ok x.accredited],
   [ok x.specialtyShortage],
   [fixed 1],
   [ok x.needsBasedDental],
   [flow (v.priorityGrantUnits.drop 2).sum],
   [fixed 2],
   [fixed 3],
   [fixed 4],
   [fixed 5],
   [ok v.grantAdminWithinLimit],
   [ok x.regulationLimits],
   [ratioIf (applied && x.asOf.stamp ≥ 20181109) x.reductionBP 10000]]

def tobaccoFund30130_58Rows (x : ExciseTreasuryData) : TradeRows :=
  let valid := x.asOf.valid2025

  [[traceIf valid "Default reference date applies absent express override"],
   [dateIf true ⟨2016,1,1⟩]]

def tobaccoFund30131_4Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000

  [[flow v.childrenUnits],
   [fractionProjection v.loanRateParts100000 (fun n => (n,100000)), day x.loanDay]]

def tobaccoFund30461_6Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let valid := x.asOf.valid2025
  let flow (n : Nat) := ratioIf valid n 10000
  let entry (k : Nat) := ok (x.programData.contains k)
  let cancerGrant (n : Nat) := ratioIf x.approvedBudget (n*v.cancerUnits) 200000

  [[flow v.cancerUnits],
   [ok x.approvedBudget],
   [cancerGrant 10],
   [cancerGrant 1],
   [cancerGrant 9],
   [cancerGrant 10, ok x.underinsured],
   [ok v.earlyCareProgram],
   [ok x.screening],
   [ok x.referral],
   [ok x.positiveSupport],
   [ok x.outreach],
   [ok x.localCoordination],
   [ok (x.serviceDate.any (fun d => d.stamp < 20140101) && x.federalAuthority && x.analogUnavailable && x.filmRateLimit)],
   [dateIf true ⟨x.asOf.year,2,28⟩, ok v.reportTimely],
   [ok v.dataComplete],
   [entry 1],
   [entry 2],
   [entry 3],
   [entry 4],
   [entry 5],
   [entry 6],
   [entry 7],
   [entry 8],
   [ok x.consultedPrograms],
   [ok x.appointedPanel],
   [traceIf x.approvedBudget "Early detection and lower mortality"],
   [ok x.preservesConfidentiality],
   [ok x.permittedDisclosure],
   [ok (x.administrativeProcedure && x.emergencyDays ≤ 180)],
   [traceIf valid "Statutory replacement provision"],
   [ok (x.authorizedContract && (!x.fiscalIntermediary || x.separateBillingNoFederalClaim))]]

def tobaccoFund30462_1Rows (x : ExciseTreasuryData) : TradeRows :=
  let v := allocateExciseTrusts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok x.cityApplied],
   [countIf v.estimateDate.isSome x.newPopulation],
   [day v.estimateDate],
   [val x.cityApplied v.cityCost],
   [ok (x.asOf.stamp ≥ 19880501 && x.estimate2227)]]

def smokeAllocationsCalcRule (k : String) (x : ExciseTreasuryData) : Option (Resolution ExciseAllocations) := do
  guard (["CA:30122@RTC30122.2005142","CA:30124@RTC30124.19951944","CA:30461@RTC30461.199490313","CA:30462@RTC30462.200422799","CA:30130.53@RTC30130.53.20164.1","CA:30130.54@RTC30130.54.20164.1","CA:30130.55@RTC30130.55.20164.1","CA:30130.56@RTC30130.56.20164.1","CA:30130.57@RTC30130.57.20164.1","CA:30130.58@RTC30130.58.20164.1","CA:30131.4@RTC30131.4.200875172","CA:30461.6@RTC30461.6.20262762","CA:30462.1@RTC30462.1.201929138"].contains k)
  let r ← applyAllocateExciseTrusts x
  return .onlyWhen true r r

theorem smokeAllocationsCalc_exact (k : String) (x : ExciseTreasuryData) (r : ExciseAllocations) :
    resolve (smokeAllocationsCalcRule k) x = some r ↔ permits (smokeAllocationsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive SmokeAllocationsQuestion where
  | tobaccoFund30122 (facts : ExciseTreasuryData)
  | tobaccoFund30124 (facts : ExciseTreasuryData)
  | tobaccoFund30461 (facts : ExciseTreasuryData)
  | tobaccoFund30462 (facts : ExciseTreasuryData)
  | tobaccoFund30130_53 (facts : ExciseTreasuryData)
  | tobaccoFund30130_54 (facts : ExciseTreasuryData)
  | tobaccoFund30130_55 (facts : ExciseTreasuryData)
  | tobaccoFund30130_56 (facts : ExciseTreasuryData)
  | tobaccoFund30130_57 (facts : ExciseTreasuryData)
  | tobaccoFund30130_58 (facts : ExciseTreasuryData)
  | tobaccoFund30131_4 (facts : ExciseTreasuryData)
  | tobaccoFund30461_6 (facts : ExciseTreasuryData)
  | tobaccoFund30462_1 (facts : ExciseTreasuryData)
  deriving Repr, ToJson, FromJson

def smokeAllocationsPlan : SmokeAllocationsQuestion → Plan TradeEffect
  | .tobaccoFund30122 x => ⟨"CA:30122@RTC30122.2005142",tobaccoFund30122Rows x⟩
  | .tobaccoFund30124 x => ⟨"CA:30124@RTC30124.19951944",tobaccoFund30124Rows x⟩
  | .tobaccoFund30461 x => ⟨"CA:30461@RTC30461.199490313",tobaccoFund30461Rows x⟩
  | .tobaccoFund30462 x => ⟨"CA:30462@RTC30462.200422799",tobaccoFund30462Rows x⟩
  | .tobaccoFund30130_53 x => ⟨"CA:30130.53@RTC30130.53.20164.1",tobaccoFund30130_53Rows x⟩
  | .tobaccoFund30130_54 x => ⟨"CA:30130.54@RTC30130.54.20164.1",tobaccoFund30130_54Rows x⟩
  | .tobaccoFund30130_55 x => ⟨"CA:30130.55@RTC30130.55.20164.1",tobaccoFund30130_55Rows x⟩
  | .tobaccoFund30130_56 x => ⟨"CA:30130.56@RTC30130.56.20164.1",tobaccoFund30130_56Rows x⟩
  | .tobaccoFund30130_57 x => ⟨"CA:30130.57@RTC30130.57.20164.1",tobaccoFund30130_57Rows x⟩
  | .tobaccoFund30130_58 x => ⟨"CA:30130.58@RTC30130.58.20164.1",tobaccoFund30130_58Rows x⟩
  | .tobaccoFund30131_4 x => ⟨"CA:30131.4@RTC30131.4.200875172",tobaccoFund30131_4Rows x⟩
  | .tobaccoFund30461_6 x => ⟨"CA:30461.6@RTC30461.6.20262762",tobaccoFund30461_6Rows x⟩
  | .tobaccoFund30462_1 x => ⟨"CA:30462.1@RTC30462.1.201929138",tobaccoFund30462_1Rows x⟩

abbrev smokeAllocationsRule := readPlan smokeAllocationsPlan
theorem smokeAllocations_cases (k : String) (x : SmokeAllocationsQuestion) (v : Judgments TradeEffect) :
    resolve (smokeAllocationsRule k) x = some v ↔ permits (smokeAllocationsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
