import TaxLaw.MarketEntries
import TaxLaw.IssuerFailures
import TaxLaw.AssessmentPriorities

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)


deriving instance Repr, ToJson, FromJson for Preparers.Excess
deriving instance Repr, ToJson, FromJson for Preparers.Withheld
deriving instance Repr, ToJson, FromJson for Preparers.Failure
inductive TrustForm6677 where
  | event | owner | distribution
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TNoticeKind where
  | ira | msa | hsa | tuition | able | education | trump
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RequestMeans where
  | broadcast | mail | print | phone
  deriving Repr, DecidableEq, ToJson, FromJson

structure StampLiability where
  willfulDefault : Bool
  willfulAttempt : Bool
  underpayment : Nat
  deriving Repr, ToJson, FromJson

structure BankruptcyPenalty where
  penaltyCode : Nat
  payAddition : Bool
  dates : Preparers.Bankrupt
  deriving Repr, ToJson, FromJson

structure ChildClaim where
  year : Nat
  ineligibleElection : Bool
  fraud : Bool
  disregard : Bool
  deriving Repr, ToJson, FromJson

structure CivilDebtor where
  personallyObligated : Bool
  officerOrEmployeeDuty : Bool
  assessmentAndDemand : Bool
  charge : Nat
  deriving Repr, ToJson, FromJson

structure CourtPenalty where
  taxCourt : Bool
  proceeding7433 : Bool
  delay : Bool
  frivolous : Bool
  failedRemedies : Bool
  multipliedVexatiously : Bool
  forCommissioner : Bool
  coveredCivilAward : Bool
  appellateOrder : Bool
  extraExpense : Nat
  deriving Repr, ToJson, FromJson

structure IncorrectRefund where
  claimed : California.Date
  employmentTax : Bool
  claim : Preparers.Excess
  deriving Repr, ToJson, FromJson

structure TrustOmission where
  form : TrustForm6677
  reportable : Nat
  dollarsCollected : Nat
  notice : Preparers.Continuing
  deriving Repr, ToJson, FromJson

structure FoundationRepeat where
  reasonableCause : Bool
  priorTax : Bool
  willful : Bool
  flagrant : Bool
  tax42 : Nat
  deriving Repr, ToJson, FromJson

structure ForeignChangePenalty where
  coveredRedetermination : Bool
  cause : Bool
  monthsLate : Nat
  deficiency : Nat
  deriving Repr, ToJson, FromJson

structure PensionForms where
  year : Nat
  reports : Nat
  forms : Nat
  overstatements : Nat
  employerDays : Nat
  trusteeDays : Nat
  summaryDays : Nat
  kind : TNoticeKind
  covered6724 : Bool
  cause : Bool
  deriving Repr, ToJson, FromJson

structure PlanRecords where
  affectedPersons : Nat
  cause : Bool
  priorPenalty : Bool
  pre1983 : Bool
  allEfforts : Bool
  deriving Repr, ToJson, FromJson

structure DebtReporting where
  unexcusedInstruments : Nat
  unexcusedIssuePrice : Option Nat
  deriving Repr, ToJson, FromJson

structure CharitableRequests where
  unexcusedOrdinaryDays : Nat
  intentionalCostsByDay : List Nat
  medium : RequestMeans
  deriving Repr, ToJson, FromJson

structure PublicRequests where
  exempt501 : Bool
  political527 : Bool
  availableFreeOrNominal : Bool
  intentionalFailure : Bool
  costByDay : List Nat
  deriving Repr, ToJson, FromJson

structure TreatyReturn where
  failures : Nat
  waived : Nat
  cCorp : Bool
  goodFaithAndCause : Bool
  deriving Repr, ToJson, FromJson

structure ContributionEvent where
  affected : Nat
  cause : Bool
  deriving Repr, ToJson, FromJson

structure DonationValue where
  knowingFailure : Bool
  sold : Bool
  priceOrClaim : Nat
  grossProceeds : Nat
  deriving Repr, ToJson, FromJson

structure CoveragePenalty where
  coveredUnexcused : Bool
  fraudulent : Bool
  laterAssistance : Nat
  deriving Repr, ToJson, FromJson

def bankruptcyRecord : BankruptcyPenalty :=
  ⟨6651,true,⟨true,false,false,some ⟨2025,1,1⟩,⟨2025,2,10⟩,⟨2025,3,10⟩,⟨2025,4,15⟩,⟨2025,4,16⟩⟩⟩
def payrollClaim : IncorrectRefund := ⟨⟨2025,7,5⟩,true,⟨1250,500,250,false,false⟩⟩
def lateTrustReturn : TrustOmission := ⟨.owner,5000,10000,⟨true,true,true,some 91⟩⟩

inductive CivilOutcome where
  | amountCents (charge : Nat)
  | precluded (byBankruptcy : Bool)
  | trustCents (permittedTotal toAssess toRefund : Nat)
  | discretionaryDollars (penaltyMax extraCostsMax : Nat)
  deriving Repr, DecidableEq, ToJson
def assessedCents : CivilOutcome → Nat
  | .amountCents n => n
  | .trustCents _ due _ => due
  | .discretionaryDollars n _ => 100*n
  | .precluded _ => 0
def assessableNat : SourceReading.Decision Nat → Nat
  | .effect n => n
  | _ => 0
def trustTotal (x : TrustOmission) :=
  Preparers.maxTrust ⟨x.form == .owner,x.reportable,x.notice,100*x.dollarsCollected⟩
def countedReports (x : PensionForms) :=
  if x.covered6724 || (x.kind == .trump && x.year ≤ 2025) then 0 else x.reports

def stampChargeValue (x : StampLiability) : CivilOutcome :=
  .amountCents (assessableNat (Preparers.stamps.rule.run ⟨some true,(x.willfulDefault || x.willfulAttempt,x.underpayment)⟩))

def insolventPenaltyValue (x : BankruptcyPenalty) : CivilOutcome :=
  .precluded (x.payAddition && [6651,6654,6655].contains x.penaltyCode && Preparers.barred x.dates)

def invalidChildElectionValue (x : ChildClaim) : CivilOutcome :=
  .amountCents (100*Preparers.newAccount x.year x.ineligibleElection x.fraud x.disregard)

def assessableCivilValue (x : CivilDebtor) : CivilOutcome :=
  .amountCents (if x.assessmentAndDemand && (x.personallyObligated || x.officerOrEmployeeDuty) then 100*x.charge else 0)

def civilCourtChargeValue (x : CourtPenalty) : CivilOutcome :=
  .discretionaryDollars
    (assessableNat (Preparers.courtCost.rule.run ⟨some true,(x.taxCourt,x.proceeding7433,x.frivolous,x.delay || x.failedRemedies)⟩))
    (if x.taxCourt && x.multipliedVexatiously then x.extraExpense else 0)

def incorrectRefundValue (x : IncorrectRefund) : CivilOutcome :=
  .amountCents (if x.claimed.valid && (!x.employmentTax || x.claimed.stamp > 20250704)
    then Preparers.incomeClaim x.claim else 0)

def foreignTrustPenaltyValue (x : TrustOmission) : CivilOutcome :=
  let total := trustTotal x
  .trustCents total (total-100*x.dollarsCollected) (100*x.dollarsCollected-total)

def foreignExchangeFailureValue (x : Preparers.Continuing) : CivilOutcome :=
  .amountCents (100*Preparers.ordinaryForeign x)

def unsupportedCertificateValue (x : Preparers.Withheld) : CivilOutcome :=
  .amountCents (100*Preparers.statementPenalty x)

def foundationRepeatValue (x : FoundationRepeat) : CivilOutcome :=
  .amountCents (100*assessableNat (Preparers.chapterLevy.rule.run ⟨some true,(x.reasonableCause,x.priorTax,x.willful,x.flagrant,x.tax42)⟩))

def foreignCreditChangeValue (x : ForeignChangePenalty) : CivilOutcome :=
  .amountCents (assessableNat (Preparers.changedForeign.rule.run ⟨some true,(!x.coveredRedetermination || x.cause,x.monthsLate,x.deficiency)⟩))

def taxFavoredReportsValue (x : PensionForms) : CivilOutcome :=
  .amountCents (if x.cause then 0 else 100*Preparers.taxFavored
    (countedReports x+x.forms,x.overstatements,x.employerDays+x.trusteeDays+x.summaryDays))

def planRecordChargeValue (x : PlanRecords) : CivilOutcome :=
  .amountCents (100*assessableNat (Preparers.details.rule.run ⟨some true,(x.cause,x.priorPenalty || x.pre1983,x.allEfforts,x.affectedPersons)⟩))

def brokerStatementChargeValue (x : Preparers.Failure) : CivilOutcome :=
  .amountCents (100*assessableNat (Preparers.brokers.rule.run ⟨some true,x⟩))

def oidReportingChargeValue (x : DebtReporting) : CivilOutcome :=
  .amountCents (Preparers.issueCharge (x.unexcusedInstruments,x.unexcusedIssuePrice))

def politicalRequestChargeValue (x : CharitableRequests) : CivilOutcome :=
  .amountCents (Preparers.solicitation x.unexcusedOrdinaryDays x.intentionalCostsByDay)

def governmentServiceOfferValue (x : PublicRequests) : CivilOutcome :=
  .amountCents (assessableNat (Preparers.publicData.rule.run ⟨some true,(x.exempt501 || x.political527,x.availableFreeOrNominal,x.intentionalFailure,x.costByDay)⟩))

def undisclosedTreatyValue (x : TreatyReturn) : CivilOutcome :=
  .amountCents (100*assessableNat (Preparers.treaty.rule.run ⟨some true,(x.failures,x.cCorp,x.goodFaithAndCause,x.waived)⟩))

def contributionNoticePenaltyValue (x : ContributionEvent) : CivilOutcome :=
  .amountCents (if x.cause then 0 else 100*min 5000 (10*x.affected))

def donatedVehicleStatementValue (x : DonationValue) : CivilOutcome :=
  .amountCents (assessableNat (Preparers.donatedCar.rule.run ⟨some true,(x.knowingFailure,x.sold,x.priceOrClaim,x.grossProceeds)⟩))

def assistanceNoticeFailureValue (x : CoveragePenalty) : CivilOutcome :=
  .amountCents (assessableNat (Preparers.benefits.rule.run ⟨some true,(x.coveredUnexcused,x.fraudulent,x.laterAssistance)⟩))


theorem excessive_employment_claim_start :
    incorrectRefundValue payrollClaim = .amountCents 10000 ∧
    incorrectRefundValue {payrollClaim with claimed := ⟨2025,7,4⟩} = .amountCents 0 :=
  by decide +kernel
theorem determination_refunds_trust_excess :
    foreignTrustPenaltyValue lateTrustReturn = .trustCents 500000 0 500000 := by decide +kernel
theorem intentional_days_separate_from_cap :
    politicalRequestChargeValue ⟨13,[4900],.mail⟩ = .amountCents 1245000 := by decide +kernel

def stampChargeRows (x : StampLiability) : TradeRows :=
  let v := stampChargeValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount true],
   [ok x.willfulDefault],
   [ok x.willfulAttempt],
   [amount true]]

def insolventPenaltyRows (x : BankruptcyPenalty) : TradeRows :=
  let v := insolventPenaltyValue x
  let ok (b : Bool) := traceIf b "Applicable finding"
  let d := x.dates

  [[traceIf (v == .precluded true) "No addition for untimely payment"],
   [ok d.estateTaxIncurredWithCourtInsufficientFundsOrder],
   [ok (d.debtorTaxIncurred.any (fun t => t.stamp < d.earlierReliefOrInvoluntaryTrustee.stamp))],
   [ok (d.debtorTaxIncurred.any (fun t => t.stamp < d.earlierReliefOrInvoluntaryTrustee.stamp))],
   [ok (d.petition.stamp < d.filingDueWithExtensions.stamp)],
   [ok (d.chargeDate.stamp ≥ d.petition.stamp)],
   [traceIf d.heldForAuthorityFromOthers "Collection from others excepted"]]

def invalidChildElectionRows (x : ChildClaim) : TradeRows :=
  let v := invalidChildElectionValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[ok (x.year ≥ 2026 && x.ineligibleElection)],
   [amount (!x.fraud && x.disregard)],
   [amount x.fraud],
   [checkIf true "§6434"],
   [checkIf true "§6662"]]

def assessableCivilRows (x : CivilDebtor) : TradeRows :=
  let v := assessableCivilValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount true],
   [ok x.officerOrEmployeeDuty]]

def civilCourtChargeRows (x : CourtPenalty) : TradeRows :=
  let v := civilCourtChargeValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount x.taxCourt],
   [ok x.delay],
   [ok x.frivolous],
   [ok x.failedRemedies],
   [amount x.taxCourt],
   [valueIf (x.taxCourt && x.multipliedVexatiously) x.extraExpense],
   [valueIf (x.taxCourt && x.multipliedVexatiously) x.extraExpense],
   [traceIf (x.taxCourt && x.multipliedVexatiously && x.forCommissioner) "Court may charge United States"],
   [amount x.proceeding7433],
   [traceIf x.coveredCivilAward "May assess and collect on notice and demand"],
   [traceIf x.appellateOrder "Certified registration and enforcement"]]

def incorrectRefundRows (x : IncorrectRefund) : TradeRows :=
  let v := incorrectRefundValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100

  [[amount true],
   [valueIf true (x.claim.requested - x.claim.allowable)],
   [traceIf x.claim.dueTo6662b6 "Reasonable cause unavailable"],
   [valueIf (x.claim.partIIOverlap > 0) x.claim.partIIOverlap]]

def foreignTrustPenaltyRows (x : TrustOmission) : TradeRows :=
  let v := foreignTrustPenaltyValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"
  let nodef := traceIf true "Deficiency procedures inapplicable"

  List.flatten
    [List.replicate 3 [ok (Preparers.active x.notice)],
     [[amount true, ratioIf (100*x.dollarsCollected > trustTotal x) (100*x.dollarsCollected-trustTotal x) 100]],
     List.replicate 3 [ratioIf (x.form == .owner) (trustTotal x) 100],
     [[valueIf true x.reportable],
      [valueIf (x.form == .event) x.reportable],
      [valueIf (x.form == .owner) x.reportable],
      [valueIf (x.form == .distribution) x.reportable],
      [traceIf (!x.notice.unexcusedFailure) "Reasonable cause excludes foreign secrecy law alone"],
      [nodef]]]

def foreignExchangeFailureRows (x : Preparers.Continuing) : TradeRows :=
  let v := foreignExchangeFailureValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let nodef := traceIf true "Deficiency procedures inapplicable"

  [[valueIf (Preparers.active x) 10000],
   [amount (Preparers.periods x > 0)],
   [nodef]]

def unsupportedCertificateRows (x : Preparers.Withheld) : TradeRows :=
  let v := unsupportedCertificateValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"
  let nodef := traceIf true "Deficiency procedures inapplicable"

  [[amount true],
   [ok x.causedDecreaseByCoveredStatement],
   [ok (!x.reasonableBasisThen)],
   [amount true],
   [ok (x.imposed ≤ x.credits+x.estimatedPayments)],
   [valueIf true x.credits],
   [valueIf true x.estimatedPayments],
   [nodef]]

def foundationRepeatRows (x : FoundationRepeat) : TradeRows :=
  let v := foundationRepeatValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount true],
   [ok x.priorTax],
   [ok (x.willful && x.flagrant)],
   [amount true]]

def foreignCreditChangeRows (x : ForeignChangePenalty) : TradeRows :=
  let v := foreignCreditChangeValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100

  [[amount true],
   [amount (x.monthsLate == 1)],
   [amount (x.monthsLate > 1)],
   [checkIf x.coveredRedetermination "§§905(c), 404A(g)(2)"]]

def taxFavoredReportsRows (x : PensionForms) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable finding"
  let nodef := traceIf true "Deficiency procedures inapplicable"

  List.flatten
    [[[valueIf (!x.cause) (50*countedReports x)],
      [valueIf (!x.cause) (50*countedReports x)],
      [ok (x.kind == .ira && countedReports x > 0)],
      [ok (x.kind == .msa && countedReports x > 0)],
      [ok (x.kind == .hsa && countedReports x > 0)],
      [ok (x.kind == .tuition && countedReports x > 0)],
      [ok (x.kind == .able && countedReports x > 0)],
      [ok (x.kind == .education && countedReports x > 0)],
      [ok (x.kind == .trump && countedReports x > 0)],
      [ok x.covered6724]],
     List.replicate 4 [valueIf (!x.cause) (100*x.overstatements)],
     [[valueIf (!x.cause) (50*x.forms)],
      [valueIf (!x.cause) (50*x.employerDays)],
      [valueIf (!x.cause) (50*x.trusteeDays)],
      [valueIf (!x.cause) (50*x.trusteeDays)],
      [valueIf (!x.cause) (50*x.summaryDays)],
      [ok x.cause],
      [nodef]]]

def planRecordChargeRows (x : PlanRecords) : TradeRows :=
  let v := planRecordChargeValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  List.flatten
    [List.replicate 4 [amount true],
     [[countIf true x.affectedPersons],
      [amount true],
      [ok x.cause],
      [ok (x.priorPenalty && x.allEfforts)],
      [ok (x.pre1983 && x.allEfforts)]]]

def brokerStatementChargeRows (x : Preparers.Failure) : TradeRows :=
  let v := brokerStatementChargeValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100

  [[amount true],
   [traceIf (assessedCents v > 0) "Cumulative"]]

def oidReportingChargeRows (x : DebtReporting) : TradeRows :=
  let nodef := traceIf true "Deficiency procedures inapplicable"

  [[valueIf true (50*x.unexcusedInstruments)],
   [ratioIf x.unexcusedIssuePrice.isSome (Preparers.issueCharge (0,x.unexcusedIssuePrice)) 100],
   [nodef]]

def politicalRequestChargeRows (x : CharitableRequests) : TradeRows :=
  let deliberate := !x.intentionalCostsByDay.isEmpty

  [[ratioIf true (Preparers.solicitation x.unexcusedOrdinaryDays []) 100],
   [checkIf true "Reasonable cause excluded"],
   [ratioIf deliberate (Preparers.solicitation 0 x.intentionalCostsByDay) 100],
   [ratioIf deliberate (Preparers.solicitation 0 x.intentionalCostsByDay) 100],
   [valueIf deliberate 1000],
   [ratioIf deliberate x.intentionalCostsByDay.sum 2],
   [ratioIf deliberate (Preparers.solicitation 0 x.intentionalCostsByDay) 100],
   [ratioIf deliberate (Preparers.solicitation 0 x.intentionalCostsByDay) 100],
   [countIf true (x.unexcusedOrdinaryDays+x.intentionalCostsByDay.length)],
   [traceIf (x.medium == .broadcast) "Day of broadcast"],
   [traceIf (x.medium == .mail) "Mailing day"],
   [traceIf (x.medium == .print) "Distribution day"],
   [traceIf (x.medium == .phone) "Solicitation day"]]

def governmentServiceOfferRows (x : PublicRequests) : TradeRows :=
  let v := governmentServiceOfferValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount true],
   [ok x.availableFreeOrNominal],
   [ok x.intentionalFailure],
   [ok x.intentionalFailure],
   [amount true],
   [amount true],
   [valueIf true 1000],
   [ratioIf true x.costByDay.sum 2],
   [ok (x.exempt501 || x.political527)],
   [ok (x.exempt501 || x.political527)],
   [ok x.exempt501],
   [ok x.political527],
   [checkIf true "Day under §6710"]]

def undisclosedTreatyRows (x : TreatyReturn) : TradeRows :=
  let v := undisclosedTreatyValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100

  [[amount true],
   [valueIf x.goodFaithAndCause x.waived],
   [amount true]]

def contributionNoticePenaltyRows (x : ContributionEvent) : TradeRows :=
  let v := contributionNoticePenaltyValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount true],
   [ok x.cause]]

def donatedVehicleStatementRows (x : DonationValue) : TradeRows :=
  let v := donatedVehicleStatementValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100

  [[amount true],
   [amount x.sold],
   [ratioIf x.sold (37*x.priceOrClaim) 100],
   [valueIf x.sold x.grossProceeds],
   [amount (!x.sold)],
   [ratioIf (!x.sold) (37*x.priceOrClaim) 100],
   [valueIf (!x.sold) 5000]]

def assistanceNoticeFailureRows (x : CoveragePenalty) : TradeRows :=
  let v := assistanceNoticeFailureValue x
  let amount (b : Bool) := ratioIf b (assessedCents v) 100
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[amount (!x.fraudulent)],
   [amount x.fraudulent],
   [valueIf x.fraudulent 250],
   [ratioIf x.fraudulent (110*x.laterAssistance) 100],
   [ok (!x.coveredUnexcused)]]

inductive CivilChargesQuestion where
  | stampCharge (facts : StampLiability)
  | insolventPenalty (facts : BankruptcyPenalty)
  | invalidChildElection (facts : ChildClaim)
  | assessableCivil (facts : CivilDebtor)
  | civilCourtCharge (facts : CourtPenalty)
  | incorrectRefund (facts : IncorrectRefund)
  | foreignTrustPenalty (facts : TrustOmission)
  | foreignExchangeFailure (facts : Preparers.Continuing)
  | unsupportedCertificate (facts : Preparers.Withheld)
  | foundationRepeat (facts : FoundationRepeat)
  | foreignCreditChange (facts : ForeignChangePenalty)
  | taxFavoredReports (facts : PensionForms)
  | planRecordCharge (facts : PlanRecords)
  | brokerStatementCharge (facts : Preparers.Failure)
  | oidReportingCharge (facts : DebtReporting)
  | politicalRequestCharge (facts : CharitableRequests)
  | governmentServiceOffer (facts : PublicRequests)
  | undisclosedTreaty (facts : TreatyReturn)
  | contributionNoticePenalty (facts : ContributionEvent)
  | donatedVehicleStatement (facts : DonationValue)
  | assistanceNoticeFailure (facts : CoveragePenalty)
  deriving Repr, ToJson, FromJson

def civilChargesPlan : CivilChargesQuestion → Plan TradeEffect
  | .stampCharge x => ⟨"US:6653",stampChargeRows x⟩
  | .insolventPenalty x => ⟨"US:6658",insolventPenaltyRows x⟩
  | .invalidChildElection x => ⟨"US:6659",invalidChildElectionRows x⟩
  | .assessableCivil x => ⟨"US:6671",assessableCivilRows x⟩
  | .civilCourtCharge x => ⟨"US:6673",civilCourtChargeRows x⟩
  | .incorrectRefund x => ⟨"US:6676",incorrectRefundRows x⟩
  | .foreignTrustPenalty x => ⟨"US:6677",foreignTrustPenaltyRows x⟩
  | .foreignExchangeFailure x => ⟨"US:6679",foreignExchangeFailureRows x⟩
  | .unsupportedCertificate x => ⟨"US:6682",unsupportedCertificateRows x⟩
  | .foundationRepeat x => ⟨"US:6684",foundationRepeatRows x⟩
  | .foreignCreditChange x => ⟨"US:6689",foreignCreditChangeRows x⟩
  | .taxFavoredReports x => ⟨"US:6693",taxFavoredReportsRows x⟩
  | .planRecordCharge x => ⟨"US:6704",planRecordChargeRows x⟩
  | .brokerStatementCharge x => ⟨"US:6705",brokerStatementChargeRows x⟩
  | .oidReportingCharge x => ⟨"US:6706",oidReportingChargeRows x⟩
  | .politicalRequestCharge x => ⟨"US:6710",politicalRequestChargeRows x⟩
  | .governmentServiceOffer x => ⟨"US:6711",governmentServiceOfferRows x⟩
  | .undisclosedTreaty x => ⟨"US:6712",undisclosedTreatyRows x⟩
  | .contributionNoticePenalty x => ⟨"US:6714",contributionNoticePenaltyRows x⟩
  | .donatedVehicleStatement x => ⟨"US:6720",donatedVehicleStatementRows x⟩
  | .assistanceNoticeFailure x => ⟨"US:6720C",assistanceNoticeFailureRows x⟩

abbrev civilChargesRule := readPlan civilChargesPlan
theorem civilCharges_cases (k : String) (x : CivilChargesQuestion) (v : Judgments TradeEffect) :
    resolve (civilChargesRule k) x = some v ↔ permits (civilChargesRule k) x v :=
  prescribed_effect _ _ _

def civilChargesAnswer (x : CivilChargesQuestion) :=
  some (match x with
    | .stampCharge q => stampChargeValue q
    | .insolventPenalty q => insolventPenaltyValue q
    | .invalidChildElection q => invalidChildElectionValue q
    | .assessableCivil q => assessableCivilValue q
    | .civilCourtCharge q => civilCourtChargeValue q
    | .incorrectRefund q => incorrectRefundValue q
    | .foreignTrustPenalty q => foreignTrustPenaltyValue q
    | .foreignExchangeFailure q => foreignExchangeFailureValue q
    | .unsupportedCertificate q => unsupportedCertificateValue q
    | .foundationRepeat q => foundationRepeatValue q
    | .foreignCreditChange q => foreignCreditChangeValue q
    | .taxFavoredReports q => taxFavoredReportsValue q
    | .planRecordCharge q => planRecordChargeValue q
    | .brokerStatementCharge q => brokerStatementChargeValue q
    | .oidReportingCharge q => oidReportingChargeValue q
    | .politicalRequestCharge q => politicalRequestChargeValue q
    | .governmentServiceOffer q => governmentServiceOfferValue q
    | .undisclosedTreaty q => undisclosedTreatyValue q
    | .contributionNoticePenalty q => contributionNoticePenaltyValue q
    | .donatedVehicleStatement q => donatedVehicleStatementValue q
    | .assistanceNoticeFailure q => assistanceNoticeFailureValue q)

def civilChargesCalcRule (k : String) (x : CivilChargesQuestion) : Option (Resolution CivilOutcome) := do
  let ok : Bool := match x with
    | .stampCharge _ => k == "US:6653"
    | .insolventPenalty _ => k == "US:6658"
    | .invalidChildElection _ => k == "US:6659"
    | .assessableCivil _ => k == "US:6671"
    | .civilCourtCharge _ => k == "US:6673"
    | .incorrectRefund _ => k == "US:6676"
    | .foreignTrustPenalty _ => k == "US:6677"
    | .foreignExchangeFailure _ => k == "US:6679"
    | .unsupportedCertificate _ => k == "US:6682"
    | .foundationRepeat _ => k == "US:6684"
    | .foreignCreditChange _ => k == "US:6689"
    | .taxFavoredReports _ => k == "US:6693"
    | .planRecordCharge _ => k == "US:6704"
    | .brokerStatementCharge _ => k == "US:6705"
    | .oidReportingCharge _ => k == "US:6706"
    | .politicalRequestCharge _ => k == "US:6710"
    | .governmentServiceOffer _ => k == "US:6711"
    | .undisclosedTreaty _ => k == "US:6712"
    | .contributionNoticePenalty _ => k == "US:6714"
    | .donatedVehicleStatement _ => k == "US:6720"
    | .assistanceNoticeFailure _ => k == "US:6720C"
  guard ok
  let r ← civilChargesAnswer x
  return .onlyWhen true r r

theorem civilChargesCalc_exact (k : String) (x : CivilChargesQuestion) (r : CivilOutcome) :
    resolve (civilChargesCalcRule k) x = some r ↔ permits (civilChargesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
