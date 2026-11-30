import TaxLaw.UnemploymentWork
import TaxLaw.StateFunds

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure UIApplicant where
  regularBenefit : Nat
  regularEligibleApartFromDisregardedTests : Bool
  profileLikelyToExhaust : Bool
  entrepreneurshipServices : Bool
  trainingApproved : Bool
  fullTimeEstablishingBusiness : Bool
  receivingAssistance : Nat
  receivingRegular : Nat
  sameBenefitsSubjectToExceptions : Bool
  budgetNeutral : Bool
  otherApprovedTerms : Bool
  deriving Repr, ToJson, FromJson

def approvedStartUp (x : UIApplicant) :=
  x.regularEligibleApartFromDisregardedTests && x.profileLikelyToExhaust && x.entrepreneurshipServices &&
    x.trainingApproved && x.fullTimeEstablishingBusiness && 20*x.receivingAssistance≤x.receivingRegular &&
    x.sameBenefitsSubjectToExceptions && x.budgetNeutral && x.otherApprovedTerms

structure ShortTimeProgram where
  voluntaryInLieuOfLayoff : Bool
  reductionBP : Nat
  stateLimitBP : Nat
  fullBenefit : Nat
  availableForUsualHours : Bool
  trainingPermitted : Bool
  healthAndRetirementProtected : Bool
  writtenPlanNoticeAndEstimates : Bool
  laborLawsSatisfied : Bool
  anyOtherTermsApproved : Bool
  deriving Repr, ToJson, FromJson

def approvedReducedHours (x : ShortTimeProgram) :=
  x.voluntaryInLieuOfLayoff && x.reductionBP≥1000 && x.reductionBP≤min 6000 x.stateLimitBP &&
  x.availableForUsualHours && x.trainingPermitted && x.healthAndRetirementProtected &&
  x.writtenPlanNoticeAndEstimates && x.laborLawsSatisfied && x.anyOtherTermsApproved

inductive WithdrawalUI where
  | benefitsOrRefund | disabilityFromEmployee | admin903 | authorizedDeduction
  | overpayment | shortTime | startup | offsetDebt | offsetPenaltyInterest | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BenefitProgram where
  stateAgency : Bool := true
  separateTrustFund : Bool := true
  employerContributions : Nat := 0
  employeePayments : Nat := 0
  permittedDisabilityAmount : Nat := 0
  withdrawal : WithdrawalUI := .benefitsOrRefund
  statutoryUseConditionsMet : Bool := true
  tribeUnder4e : Bool := false
  selfEmployment : Option UIApplicant := none
  reducedHours : Option ShortTimeProgram := none
  deriving Repr, ToJson, FromJson

def lawfulUseUI (b : BenefitProgram) :=
  b.statutoryUseConditionsMet && match b.withdrawal with
  | .other => false
  | .disabilityFromEmployee => b.permittedDisabilityAmount≤b.employeePayments
  | .startup => b.selfEmployment.any approvedStartUp
  | .shortTime => b.reducedHours.any approvedReducedHours
  | _ => true

def fundUseRows (b : BenefitProgram) : TradeRows :=
  let ok := lawfulUseUI b
  let use := fun r => ok && b.withdrawal==r
  [[valueIf (use .disabilityFromEmployee) b.permittedDisabilityAmount],
   [traceIf (use .admin903) "Authorized special administration"],
   [traceIf (use .authorizedDeduction) "Approved elected premiums or withholding"],
   [traceIf (use .overpayment) "Recover benefit overpayments"],
   [traceIf (use .shortTime) "Short-time benefits"],[traceIf (use .startup) "Self-employment allowance"]]

def definitionsUIRows (x : EmployerPayPeriod) (b : BenefitProgram) : TradeRows :=
  let s := x.services
  let e := s.employerForm
  let a := domesticEmployingPerson e
  let farm := s.employer.kind==.agriculture
  let ship := s.vesselOwnedOrBareboatUS && s.vesselRunByDOTAgent
  let crew := s.farmCrew
  let leader := crew.any leaderEmploys
  let owner := crew.isSome && !leader
  let student := s.camp
  let tax := fun k => valueIf (uiWageItem x k>0) (uiWageItem x k)
  let vest := uiWageItem x .uncountedDeferredNowVested>0
  [[traceIf b.stateAgency "Agency administering state law"],
   [traceIf (b.separateTrustFund && lawfulUseUI b) "Unemployment fund"]] ++ fundUseRows b ++
  [[valueIf true b.employerContributions],[traceIf b.stateAgency "Cash benefit for unemployment"],
   [traceIf s.employee3121dExcludingNamedClasses "Employee excluding §§3121(d)(3)(B),(C) and (4)"],
   [traceIf (futaTerritory s) "Geographical scope"],[traceIf s.prOrVirginIslands "Included territory"],
   [traceIf (s.withinUS || s.prOrVirginIslands) "Within United States"],[traceIf a "American employer"],
   [traceIf (e==.individualResident) "Resident individual"],
   [traceIf (a && match e with | .partnership .. => true | _ => false) "Two-thirds resident partners"],
   [traceIf (e==.trustAllTrusteesResident) "All resident trustees"],[traceIf (e==.usCorporation) "Domestic corporation"],
   [traceIf s.citizenTerritory "Included citizen"],[traceIf farm "Agricultural labor"],
   [traceIf (farm && s.cooperativeProduceMajority) "Group produced over half"],[traceIf false "Reserved"],
   [traceIf s.americanCarrierWithContractOrPort "Qualifying vessel or aircraft"],
   [traceIf ship "Include crew"],[traceIf s.vesselOwnedOrBareboatUS "US ownership or charter"],
   [traceIf s.vesselRunByDOTAgent "Transportation agent"],[traceIf ship "Agent as employer"],
   [traceIf leader "Crew leader employment"],[traceIf leader "Registration or machine test"],
   [traceIf (crew.any (·.validRegistration)) "Registered"],[traceIf (crew.any (·.operatesEquipment)) "Equipment crew"],
   [traceIf (crew.any (fun t => !t.employedByFarmer3121)) "Not farmer's employee"],
   [traceIf owner "No leader employment"],[traceIf owner "Other person is employer"],
   [valueIf owner ((crew.map (·.paidToCrew)).getD 0)],
   [traceIf (crew.any qualifiesCrewLeader) "Crew leader"],[traceIf (crew.any (·.furnishesWorkers)) "Furnishes"],
   [traceIf (crew.any (·.paysWorkers)) "Pays"],[traceIf (crew.any (fun t => !t.writtenEmployeeAgreement)) "No employee agreement"],
   [valueIf x.commonPaymaster (uiGross x)],
   [traceIf (student.any fullCampStudent) "Full-time student"],[traceIf (student.any (·.enrolledFullTime)) "In term"],
   [traceIf (student.any (·.betweenTerms)) "Between terms"],[traceIf (student.any (·.enrolledLastTerm)) "Last term"],
   [traceIf (student.any (·.reasonableAssuranceNextTerm)) "Next term assured"],
   [tax .qualifiedDeferral,tax .pickup414],[tax .qualifiedDeferral],[tax .pickup414],
   [countIf vest (max x.deferredServiceDay x.vestingDay)],[countIf vest x.deferredServiceDay],[countIf vest x.vestingDay],
   [tax .earlierIncludedOrEarnings],[tax .uncountedDeferredNowVested],
   [tax .reportedTip],[traceIf (uiWageItem x .reportedTip>0 && periodIsEmployment x) "Tips from employment"],
   [tax .reportedTip]]

def specialProgramRows (b : BenefitProgram) : TradeRows :=
  let se := b.selfEmployment
  let short := b.reducedHours
  let startup := se.any approvedStartUp
  let reduced := short.any approvedReducedHours
  let dollar := (se.map (·.regularBenefit)).getD 0
  let pro := (short.map (fun q => q.reductionBP*q.fullBenefit)).getD 0
  let s := fun f => traceIf (se.any f) "Assistance condition satisfied"
  let t := fun f => traceIf (short.any f) "Short-time condition satisfied"
  [[traceIf startup "Self-employment assistance program"],[valueIf startup dollar],[valueIf startup dollar],
   [traceIf startup "Waive ordinary work search and availability"],[traceIf startup "Disregard self-employment earnings"],
   [traceIf startup "Consider unemployed"],[traceIf startup "Continue subject to conditions"],
   [traceIf startup "Eligible for allowance"],[s (·.regularEligibleApartFromDisregardedTests)],
   [s (·.profileLikelyToExhaust)],[s (fun y => y.entrepreneurshipServices && y.trainingApproved)],
   [s (·.entrepreneurshipServices)],[s (·.trainingApproved)],[s (·.fullTimeEstablishingBusiness)],
   [countIf se.isSome (((se.map (·.receivingRegular)).getD 0)/20)],[s (·.budgetNeutral)],[s (·.otherApprovedTerms)],
   [traceIf b.tribeUnder4e "Recognized tribe"],[traceIf reduced "Short-time compensation program"],
   [t (·.voluntaryInLieuOfLayoff)],[t (·.voluntaryInLieuOfLayoff)],
   [ratioIf reduced ((short.map (·.reductionBP)).getD 0) 10000],[ratioIf reduced pro 10000],
   [t (·.availableForUsualHours)],[t (·.trainingPermitted)],[t (·.healthAndRetirementProtected)],
   [t (·.writtenPlanNoticeAndEstimates)],[t (·.laborLawsSatisfied)],[t (·.anyOtherTermsApproved)]]

structure UnemploymentPeriod where
  period : EmployerPayPeriod
  prior : Nat := 0
  benefitRules : BenefitProgram := {}
  deriving Repr, ToJson, FromJson

def unemploymentBaseRows (x : UnemploymentPeriod) :=
  wageUIRows x.period x.prior ++ serviceUIRows x.period ++
    definitionsUIRows x.period x.benefitRules ++ specialProgramRows x.benefitRules

def deemedUIGross (x : EmployerPayPeriod) : TradeRows :=
  [[valueIf (x.authorizedDeductionAndRemittance>0) x.authorizedDeductionAndRemittance,
    traceIf (x.authorizedDeductionAndRemittance>0) "Part of gross remuneration when deducted"]]

def limitedImmunity (x : ServiceForUI) : TradeRows :=
  [[traceIf x.governmentSpecificExemption "Express exemption by reference to FUTA",
    traceIf (!x.governmentSpecificExemption && !exemptUIParty x) "General tax immunity insufficient for §3301"]]

def futaTitleRows (chapter : Nat) : TradeRows :=
  [[traceIf (chapter==23) "Federal Unemployment Tax Act"]]

end TaxLaw.BusinessCreditsLaw
