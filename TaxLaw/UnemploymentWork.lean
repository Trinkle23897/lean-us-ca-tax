import TaxLaw.UnemploymentBase
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive EmployerLocation where
  | individualResident | partnership (residents allPartners : Nat)
  | trustAllTrusteesResident | usCorporation | other
  deriving Repr, DecidableEq, ToJson, FromJson

def domesticEmployingPerson : EmployerLocation → Bool
  | .individualResident | .trustAllTrusteesResident | .usCorporation => true
  | .partnership n d => n≤d && d>0 && 3*n≥2*d
  | .other => false

inductive UIParty where
  | ordinary | exemptFederal | exemptStateOrTribe | charity501c3 | railway
  | otherExempt | foreignGovernment | whollyForeignInstrumentality | internationalBody
  deriving Repr, DecidableEq, ToJson, FromJson

inductive JobExclusion where
  | none | spouseOrParentOfEmployer | childOfEmployer | schoolStudentOrAdvisedSpouse
  | certifiedCoopNotForEmployer | patientOfHospital | accreditedStudentNurse
  | insuranceCommissionsOnly | deliversPapersToConsumer | newsRetailMargin
  | aquatic | crew3121b20 | nonresidentStudentOrVisitor | inmate
  deriving Repr, DecidableEq, ToJson, FromJson

structure CampService where
  enrolledFullTime : Bool
  betweenTerms : Bool
  enrolledLastTerm : Bool
  reasonableAssuranceNextTerm : Bool
  monthsOperated : Nat
  monthsPrevious : Nat
  lowSixMonthsSales : Nat
  remainingSixMonthsSales : Nat
  weeks : Nat
  deriving Repr, ToJson, FromJson

def fullCampStudent (x : CampService) :=
  x.enrolledFullTime || (x.betweenTerms && x.enrolledLastTerm && x.reasonableAssuranceNextTerm)

def campMonths (x : CampService) := x.monthsOperated≤7 && x.monthsPrevious≤7
def campReceipts (x : CampService) : Bool := 3*x.lowSixMonthsSales≤x.remainingSixMonthsSales
def summerEmployment (x : CampService) :=
  fullCampStudent x && (campMonths x || campReceipts x) && x.weeks<13

structure FarmCrew where
  furnishesWorkers : Bool
  paysWorkers : Bool
  writtenEmployeeAgreement : Bool
  validRegistration : Bool
  operatesEquipment : Bool
  employedByFarmer3121 : Bool
  paidToCrew : Nat
  deriving Repr, ToJson, FromJson

def qualifiesCrewLeader (c : FarmCrew) := c.furnishesWorkers && c.paysWorkers && !c.writtenEmployeeAgreement
def leaderEmploys (c : FarmCrew) :=
  qualifiesCrewLeader c && (c.validRegistration || c.operatesEquipment) && !c.employedByFarmer3121

structure ServiceForUI where
  /-- Sector-specific quarter totals and weeks. Count ten workers for farm weeks
      and include H-2A labor in the farm threshold. Exclude home pay from ordinary tests. -/
  employer : Payroll.Employer
  withinUS : Bool := true
  prOrVirginIslands : Bool := false
  citizenUS : Bool := true
  citizenTerritory : Bool := false
  contiguousAgreement : Bool := false
  employerForm : EmployerLocation := .usCorporation
  americanCarrierWithContractOrPort : Bool := false
  foreignCarrierOutsideService : Bool := false
  vesselOwnedOrBareboatUS : Bool := false
  vesselRunByDOTAgent : Bool := false
  employee3121dExcludingNamedClasses : Bool := true
  tribeInDefault3309d : Bool := false
  governmentSpecificExemption : Bool := false
  party : UIParty := .ordinary
  reciprocalForeignService : Bool := false
  stateDepartmentCertifies : Bool := false
  job : JobExclusion := .none
  age : Nat := 30
  netTonnageAboveTen : Bool := false
  commercialSalmonOrHalibut : Bool := false
  temporaryFarmImmigrant : Bool := false
  cooperativeProduceMajority : Bool := false
  farmCrew : Option FarmCrew := none
  payerIsCrewLeader : Bool := false
  otherOutsideBusiness : Bool := false
  quarterRemuneration : Nat := 0
  quarterCash : Nat := 0
  irregularDays : Nat := 0
  precedingQuarterDays : Nat := 0
  camp : Option CampService := none
  deriving Repr, ToJson, FromJson

def futaTerritory (s : ServiceForUI) :=
  !s.foreignCarrierOutsideService && (s.withinUS || s.prOrVirginIslands ||
    s.americanCarrierWithContractOrPort || (!s.contiguousAgreement && (s.citizenUS || s.citizenTerritory) &&
      domesticEmployingPerson s.employerForm))

def exemptUIParty (s : ServiceForUI) :=
  match s.party with
  | .ordinary => false
  | .exemptFederal => !(s.vesselOwnedOrBareboatUS && s.vesselRunByDOTAgent)
  | .exemptStateOrTribe => !s.tribeInDefault3309d
  | .otherExempt => s.quarterRemuneration<50
  | .whollyForeignInstrumentality => s.reciprocalForeignService && s.stateDepartmentCertifies
  | _ => true

def jobIsExcluded (s : ServiceForUI) :=
  match s.job with
  | .none => false
  | .childOfEmployer => s.age<21
  | .deliversPapersToConsumer => s.age<18
  | .aquatic => !(s.netTonnageAboveTen || s.commercialSalmonOrHalibut)
  | _ => true

def employment3306 (s : ServiceForUI) :=
  Payroll.isEmployer s.employer && s.employee3121dExcludingNamedClasses && futaTerritory s &&
    !exemptUIParty s && !s.governmentSpecificExemption && !jobIsExcluded s &&
    !(s.camp.any summerEmployment) && (s.employer.kind != .agriculture ||
      (!s.temporaryFarmImmigrant && s.farmCrew.all (fun c => leaderEmploys c==s.payerIsCrewLeader))) &&
    (!s.otherOutsideBusiness || (s.quarterCash≥50 && max s.irregularDays s.precedingQuarterDays≥24))

/-- Categories represent only the part of the item satisfying the named
    statutory exclusion. Split an item before assigning partially exempt pay. -/
inductive Wage3306 where
  | regular
  | systemMedical
  | systemDeath
  | disabilityInsuranceOrWorkersComp
  | afterSixFullMonthsSickness
  | qualifiedTrustExceptEmployee
  | qualifiedAnnuity
  | nonElectiveSEP
  | noReduction403b
  | exemptDeferredGovernment
  | pensionCostAdjustment
  | excluded125
  | nonElectiveSimple
  | employerPaysFICA
  | employerPaysStateUI
  | nonCashOutsideBusiness
  | moving217
  | deathOrDisabilitySeparation
  | wouldReceiveAnyway
  | agricultureNoncash
  | educationCareOrMilitary
  | meals119
  | deathPriorYear
  | awardLoanScholarshipFringe
  | medicalSaving106b
  | healthSaving106d
  | statutoryOptionExercise
  | statutoryOptionDisposition
  | volunteer139b
  | thirdPartyTaxableSickness
  | qualifiedDeferral
  | pickup414
  | uncountedDeferredNowVested
  | earlierIncludedOrEarnings
  | reportedTip
  | unreportedTip
  deriving Repr, DecidableEq, ToJson, FromJson

def countsForUI (s : ServiceForUI) : Wage3306 → Bool
  | .regular | .wouldReceiveAnyway | .thirdPartyTaxableSickness | .qualifiedDeferral
  | .pickup414 | .uncountedDeferredNowVested | .reportedTip => true
  | .employerPaysFICA | .employerPaysStateUI => s.employer.kind==.ordinary
  | .nonCashOutsideBusiness => !s.otherOutsideBusiness && s.employer.kind==.ordinary
  | .agricultureNoncash => s.employer.kind != .agriculture
  | _ => false

inductive CreditState where
  | california | virginIslands | ordinary | noStateCoverage
  deriving Repr, DecidableEq, ToJson, FromJson

structure EmployerPayPeriod where
  services : ServiceForUI
  /-- A mixed period of at most 31 days, without any railroad service,
      reports equal units of time for the covered and uncovered services. -/
  mixedPeriodUnits : Option (Nat × Nat) := none
  wages : List (Wage3306 × Nat)
  sourceState : CreditState
  authorizedDeductionAndRemittance : Nat := 0
  commonPaymaster : Bool := false
  deferredServiceDay : Nat := 0
  vestingDay : Nat := 0
  deriving Repr, ToJson, FromJson

def periodIsEmployment (x : EmployerPayPeriod) :=
  let s := x.services
  match x.mixedPeriodUnits with
  | none => employment3306 s
  | some (covered,other) => s.party != UIParty.railway && Payroll.isEmployer s.employer && covered>0 && covered≥other

def uiGross (x : EmployerPayPeriod) :=
  if !periodIsEmployment x then 0 else
    ((x.wages.filter (fun e => countsForUI x.services e.1)).map (·.2)).sum

def uiWageItem (x : EmployerPayPeriod) (k : Wage3306) :=
  ((x.wages.filter (fun e => e.1==k)).map (·.2)).sum

structure UIFirstWages where
  employeeID : Nat
  predecessorInQualifiedSuccession : Nat := 0
  paidInOrder : List EmployerPayPeriod
  deriving Repr, ToJson, FromJson

def firstWages (x : UIFirstWages) : List (CreditState × Nat) :=
  let init : Nat × List (CreditState × Nat) := (7000-x.predecessorInQualifiedSuccession,[])
  let folded := x.paidInOrder.foldl (fun acc p =>
    let first := min acc.1 (uiGross p)
    (acc.1-first,(p.sourceState,first)::acc.2)) init
  folded.2.reverse

def sectorAmounts (q : Payroll.Employer) :=
  (max q.thisYear.largestSingleQuarter q.lastYear.largestSingleQuarter,
   max q.thisYear.differentWeeksWithMinimumHeadcountOnSomeDay q.lastYear.differentWeeksWithMinimumHeadcountOnSomeDay)

def wageUIRows (x : EmployerPayPeriod) (prior : Nat) : TradeRows :=
  let q := x.services.employer
  let farm := q.kind==.agriculture
  let home := q.kind==.home
  let ordinary := q.kind==.ordinary
  let numbers := sectorAmounts q
  let amount := fun k => valueIf (uiWageItem x k>0) (uiWageItem x k)
  [[traceIf true "FUTA"],[traceIf (ordinary && Payroll.isEmployer q) "Employer"],
   [valueIf (ordinary && numbers.1≥1500) numbers.1],[countIf (ordinary && numbers.2≥20) numbers.2],
   [traceIf ordinary "Excludes domestic service"],[traceIf (farm && Payroll.isEmployer q) "Farm employer"],
   [valueIf (farm && numbers.1≥20000) numbers.1],[countIf (farm && numbers.2≥20) numbers.2],
   [valueIf (home && numbers.1≥1000) numbers.1],[traceIf home "Separate non-domestic coverage test"],
   [valueIf true (uiGross x)],[valueIf true (min (uiGross x) (7000-prior):Nat)],
   [amount .systemMedical,amount .systemDeath,amount .disabilityInsuranceOrWorkersComp],
   [amount .disabilityInsuranceOrWorkersComp],
   [amount .systemMedical],
   [amount .systemDeath],
   [traceIf false "Repealed"],
   [amount .afterSixFullMonthsSickness],
   [amount .qualifiedTrustExceptEmployee,amount .qualifiedAnnuity,amount .nonElectiveSEP,amount .noReduction403b,amount .exemptDeferredGovernment,amount .pensionCostAdjustment,amount .excluded125,amount .nonElectiveSimple],
   [amount .qualifiedTrustExceptEmployee],
   [amount .qualifiedAnnuity],
   [amount .nonElectiveSEP],
   [amount .noReduction403b],
   [amount .exemptDeferredGovernment],
   [amount .pensionCostAdjustment],
   [amount .excluded125],
   [amount .nonElectiveSimple],
   [amount .employerPaysFICA,amount .employerPaysStateUI],
   [amount .employerPaysFICA],
   [amount .employerPaysStateUI],
   [amount .employerPaysFICA,amount .employerPaysStateUI],
   [amount .nonCashOutsideBusiness],
   [traceIf false "Repealed"],
   [amount .moving217],
   [amount .deathOrDisabilitySeparation],
   [amount .deathOrDisabilitySeparation],
   [amount .deathOrDisabilitySeparation],
   [amount .wouldReceiveAnyway],
   [amount .agricultureNoncash],
   [traceIf false "Repealed"],
   [amount .educationCareOrMilitary],
   [amount .meals119],
   [amount .deathPriorYear],
   [amount .awardLoanScholarshipFringe],
   [amount .medicalSaving106b],
   [amount .healthSaving106d],
   [amount .statutoryOptionExercise,amount .statutoryOptionDisposition],
   [amount .statutoryOptionExercise],
   [amount .statutoryOptionDisposition],
   [amount .volunteer139b],
   [amount .thirdPartyTaxableSickness]]

def serviceUIRows (x : EmployerPayPeriod) : TradeRows :=
  let s := x.services
  let k := s.employer.kind
  let n := sectorAmounts s.employer
  let farm := k==.agriculture
  let party := fun a => traceIf (s.party==a && exemptUIParty s) "Exclude employment"
  let job := fun a => traceIf (s.job==a && jobIsExcluded s) "Exclude service"
  let aquatic := s.job==.aquatic
  let outside := s.otherOutsideBusiness
  let camp := s.camp
  [[traceIf (employment3306 s) "Covered employment"],
   [traceIf farm "Farm labor"],[traceIf (farm && Payroll.isEmployer s.employer) "Farm threshold"],
   [valueIf (farm && n.1≥20000) n.1],[countIf (farm && n.2≥20) n.2],
   [traceIf (farm && s.temporaryFarmImmigrant) "Exempt temporary farm worker"],
   [traceIf (k==.home && !Payroll.isEmployer s.employer) "Domestic exception"],
   [valueIf outside s.quarterCash],[countIf (outside && s.irregularDays≥24) s.irregularDays],
   [countIf (outside && s.precedingQuarterDays≥24) s.precedingQuarterDays],
   [traceIf s.foreignCarrierOutsideService "Foreign carrier"],[job .spouseOrParentOfEmployer,job .childOfEmployer],
   [party .exemptFederal],[party .exemptFederal],[traceIf s.governmentSpecificExemption "Specific exemption"],
   [party .exemptStateOrTribe],[party .charity501c3],[party .railway],[party .otherExempt],
   [job .schoolStudentOrAdvisedSpouse],[job .certifiedCoopNotForEmployer],[job .patientOfHospital],
   [party .foreignGovernment],[party .whollyForeignInstrumentality],
   [traceIf s.reciprocalForeignService "Equivalent services"],[traceIf s.stateDepartmentCertifies "Certified reciprocity"],
   [job .accreditedStudentNurse],[job .insuranceCommissionsOnly],[job .deliversPapersToConsumer],[job .newsRetailMargin],
   [party .internationalBody],[job .aquatic],[traceIf (aquatic && s.commercialSalmonOrHalibut) "Commercial catch exception"],
   [traceIf (aquatic && s.netTonnageAboveTen) "Tonnage exception"],[job .crew3121b20],[job .nonresidentStudentOrVisitor],
   [traceIf (camp.any summerEmployment) "Camp worker excluded"],[traceIf camp.isSome "Camp test"],
   [traceIf (camp.any campMonths) "At most seven months"],[traceIf (camp.any campReceipts) "Low seasonal receipts"],
   [countIf (camp.any summerEmployment) ((camp.map (·.weeks)).getD 0)],[job .inmate],
   [valueIf x.mixedPeriodUnits.isSome (uiGross x)]]

end TaxLaw.BusinessCreditsLaw
