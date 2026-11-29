import TaxLaw.SourceReading
import TaxLaw.Casualty

namespace TaxLaw.Disaster
open SourceReading California

-- IRC §165. Query a particular step, not a deduction of all the
-- alternative amounts at once. Dollar amounts in these queries.
inductive Purpose where
  | tradeBusiness | forProfit | personalCasualtyOrTheft | otherPersonal
  deriving DecidableEq
inductive Classification where
  | outside | ordinary (amount : Nat)
  | subject1211and1212 (amount : Nat)
  | subject165h (amount : Nat)
  deriving DecidableEq

structure General where
  individual : Bool
  purpose : Purpose
  capitalSaleOrExchange : Bool
  yearOtherwiseSustained : Nat
  theftDiscoveredIn : Option Nat
  lossBasedOn1011 : Nat
  insuranceOrOtherRecovery : Nat

def lossYear (x : General) := x.theftDiscoveredIn.getD x.yearOtherwiseSustained

def classify (x : General) : Classification :=
  let net := x.lossBasedOn1011 - x.insuranceOrOtherRecovery
  if lossYear x != 2025 || (x.individual && x.purpose == .otherPersonal) then .outside
  else if x.individual && x.purpose == .personalCasualtyOrTheft then .subject165h net
  else if x.capitalSaleOrExchange then .subject1211and1212 net else .ordinary net

-- PL 119-21 §70114. The new haircut first applies AFTER 2025.
-- Return tenths of a dollar so that the ratio remains exact.
def wagering (after2025 : Bool) (loss expenses winnings : Nat) :=
  min (winnings*10) ((loss+expenses)*(if after2025 then 9 else 10))

theorem same_wins (stake expenses won : Nat) :
    wagering true stake expenses won ≤ wagering false stake expenses won ∧
    wagering false stake expenses won ≤ 10*won := by
  unfold wagering; simp only [ite_true,Bool.false_eq_true,ite_false]; omega

structure Receipts where
  allOtherActive : Nat
  ordinaryEmployeeRent : Nat
  deferredOperatingAssetPriceInterest : Nat
  passiveRoyaltiesOtherRentsDividendsOtherInterestAnnuities : Nat
  gainsOnStockAndSecurities : Nat

def active (c : Receipts) := c.allOtherActive + c.ordinaryEmployeeRent + c.deferredOperatingAssetPriceInterest
def substantial (c : Receipts) : Bool :=
  10 * active c > 9 * (active c+c.passiveRoyaltiesOtherRentsDividendsOtherInterestAnnuities+c.gainsOnStockAndSecurities)

inductive Instrument where
  | share | stockRight | debt (corporationGovernmentOrSubdivision couponsOrRegistered : Bool) | other

def security : Instrument → Bool
  | .share | .stockRight => true
  | .debt a b => a && b
  | .other => false

structure Worthless where
  instrument : Instrument
  capitalAndBecameWorthlessThisYear : Bool
  taxpayerDomesticCorporation : Bool
  directOwnership1504a2 : Bool
  allYears : Receipts
  taxYearLastDay : Date

def deemedCapitalSale (w : Worthless) :=
  if w.capitalAndBecameWorthlessThisYear && security w.instrument &&
    !(w.taxpayerDomesticCorporation && w.directOwnership1504a2 && substantial w.allYears)
  then some w.taxYearLastDay else none

structure RegistrationRule where
  required163f2 : Bool
  registeredUnder163f : Bool
  issuanceSubjectTo4701 : Bool
  foreignBusiness : Bool
  registeredBrokerDealerOrdinarySaleToCustomers : Bool
  prescribedReports : Bool
  promptlySurrenderedForRegisteredReplacement : Bool
  guardsAgainstOtherUSDelivery : Bool
  exemptingRegulationApplies : Bool

def regulationPermitted (x : RegistrationRule) :=
  (x.foreignBusiness || x.registeredBrokerDealerOrdinarySaleToCustomers || x.prescribedReports ||
    x.promptlySurrenderedForRegisteredReplacement) && x.guardsAgainstOtherUSDelivery

def registeredResult (x : RegistrationRule) :=
  let exempt := regulationPermitted x && x.exemptingRegulationApplies
  (regulationPermitted x,exempt,
   x.required163f2 && !x.registeredUnder163f && !x.issuanceSubjectTo4701 && !exempt)

structure Insolvency where
  individual : Bool
  bank581institution591insuredOrStateProtectedCreditUnionOrCharteredSupervisedSimilar : Bool
  depositAccountOrWithdrawableRepurchasableShare : Bool
  insolvencyOrBankruptcyLossEstimableAtClose : Bool
  onePercentOwnerOrOfficer : Bool
  relativeListedOr267bOfSuchOwnerOrOfficer : Bool
  anyFederalInsuranceOnThisDeposit : Bool
  expectedStateProceeds : Nat
  totalEstimatedLossAtInstitution : Nat
  marriedSeparate : Bool
  seekOrdinaryInsteadOfCasualty : Bool

def maximumOrdinary (x : Insolvency) :=
  (if x.marriedSeparate then 10000 else 20000)-x.expectedStateProceeds

def electDeposit (x : Insolvency) : Classification :=
  if !x.individual || !x.bank581institution591insuredOrStateProtectedCreditUnionOrCharteredSupervisedSimilar ||
    !x.depositAccountOrWithdrawableRepurchasableShare || !x.insolvencyOrBankruptcyLossEstimableAtClose ||
    x.onePercentOwnerOrOfficer || x.relativeListedOr267bOfSuchOwnerOrOfficer then .outside
  else if !x.seekOrdinaryInsteadOfCasualty then .subject165h x.totalEstimatedLossAtInstitution
  else if x.anyFederalInsuranceOnThisDeposit then .outside
  else .ordinary (min (maximumOrdinary x) x.totalEstimatedLossAtInstitution)

theorem no_insured_ordinary (x : Insolvency) (ordinary : x.seekOrdinaryInsteadOfCasualty)
    (protectedDeposit : x.anyFederalInsuranceOnThisDeposit) :
    electDeposit x = .outside := by simp [electDeposit,ordinary,protectedDeposit]

structure Election where
  areaAndLossFromStaffordDisaster : Bool
  properlyElected : Bool
  disasterYear : Nat
  loss : Nat
  uncompensatedAsOfClaim : Nat

def earlier (e : Election) :=
  if e.areaAndLossFromStaffordDisaster && e.properlyElected then
    some (e.disasterYear-1,min e.loss e.uncompensatedAsOfClaim) else none

structure Unsafe where
  homeInStaffordAssistanceAreaUnsafeDueToDisaster : Bool
  orderedDemolishOrMoveByRelevantStateOrLocalGovernment : Bool
  determination : Nat
  order : Nat

def treatedAsDisaster (s : Unsafe) :=
  s.homeInStaffordAssistanceAreaUnsafeDueToDisaster &&
  s.orderedDemolishOrMoveByRelevantStateOrLocalGovernment && s.order ≤ s.determination+120

-- §165(h)(5)(C) expansion only after 2025. DC mayor and listed
-- territories count. Both officials must find sufficient severity.
def otherStateDisaster (year : Nat) (coveredCatastrophe governor secretary : Bool) :=
  year > 2025 && coveredCatastrophe && governor && secretary

inductive Query where
  | general (x : General)
  | gaming (loss allowedExpenses wins : Nat)
  | worthless (x : Worthless)
  | personal (jointOrSingleUnit : List Casualty.Loss) (recognizedGains agi : Nat)
  | trustAGI (asIndividual administrationCosts : Int)
  | stateDeclaration (qualifyingCause governorAndSecretary : Bool)
  | earlier (x : Election)
  | dwelling (x : Unsafe)
  | registered (x : RegistrationRule)
  | depositElection (x : Insolvency)
  | crossReferences

inductive Ruling where
  | classOf (x : Classification)
  | tentativeGamingTenths (n : Nat)
  | capitalSaleAsOf (date : Option Date)
  | personalLosses (v : Casualty.Allowed)
  | trustAGI (v : Int)
  | recognized (a : Bool)
  | priorYearAndMaximum (facts : Option (Nat × Nat)) (guidanceMayAcceptFederalLoanAppraisal : Bool)
  | registration (mayWaive exemptHereAnd1287 disallowLoss : Bool)
  | institution (x : Classification) (allThisYearsDepositsConsentToRevokeDisplaces166 : Bool)
  | consult (otherLaws : List Nat)

def answer : Query → Ruling
  | .general x => .classOf (classify x)
  | .gaming l a w => .tentativeGamingTenths (wagering false l a w)
  | .worthless x => .capitalSaleAsOf (deemedCapitalSale x)
  | .personal joint gains agi => .personalLosses (Casualty.allowance
      (joint.foldl (Casualty.accumulate false) {}) gains agi)
  | .trustAGI agi cost => .trustAGI (agi-cost)
  | .stateDeclaration cause approval => .recognized (otherStateDisaster 2025 cause approval approval)
  | .earlier x => .priorYearAndMaximum (earlier x) true
  | .dwelling x => .recognized (treatedAsDisaster x)
  | .registered x =>
    let (may,waived,barred) := registeredResult x
    .registration may waived barred
  | .depositElection x =>
    let result := electDeposit x
    .institution result (result != .outside)
  | .crossReferences => .consult [582,271,1242,1243,1244]

def losses : Article "US:165" := ⟨direct (fun _ => true) answer⟩

-- These are references to the *specified* federal provisions
-- and acts. Do not import a renumbered §165(h)(3).
inductive StateAdjustment where
  | oldDisaster165h3 | limitation165h5 | tcja11028c | CAA304EE | disasterAct2
  | other
  deriving DecidableEq

def notImported : Article "CA:17204" :=
  ⟨direct (fun a : StateAdjustment => a != .other) (fun _ => false)⟩

structure CAElection where
  startYear : Nat
  governorDeclaredLocalCAEmergency : Bool
  resultingLoss : Nat
  validElectionReturnOrAmendmentDay : Option Nat
  extendedDueDayForDisasterYear : Nat
  speciallyOverridesNOLProtection : Bool

def applicable (s : CAElection) :=
  s.governorDeclaredLocalCAEmergency && 2014 ≤ s.startYear && s.startYear < 2029

structure CAEffect where
  priorYearElectionInTimeDespite18572 : Bool
  protectAttributableNOLFromCurtailment : Bool
  exceptNOLSection : Nat
  annualMayReportFrom2025 : Option String
  repeal : Nat

def caEffect (company : Bool) (s : CAElection) : CAEffect :=
  ⟨s.validElectionReturnOrAmendmentDay.any (fun d => d ≤ s.extendedDueDayForDisasterYear),
   !s.speciallyOverridesNOLProtection,if company then 24416 else 17276,
   if company then none else some "FTB must report both deduction counts to Legislature by May 1 under Gov. §9795, exception to §19542. Purpose is relief for destroyed or damaged property",
   20291201⟩

def individualLoss : Article "CA:17207.14" := ⟨direct applicable (caEffect false)⟩
def companyLoss : Article "CA:24347.14" := ⟨direct applicable (caEffect true)⟩

theorem upper_cutoff (s : CAElection) (yr : s.startYear ≥ 2029) :
    applicable s = false := by simp [applicable,Nat.not_lt.mpr yr]

end TaxLaw.Disaster
