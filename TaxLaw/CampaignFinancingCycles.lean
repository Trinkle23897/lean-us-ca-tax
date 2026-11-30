import TaxLaw.MarketEntries
import TaxLaw.CampaignAccounts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Checkoff.Campaign
deriving instance Repr, ToJson for Checkoff.Party
inductive CampaignViolation where
  | none | spend | excessGifts | misuse | falseReport | missingReport | kickback | disclosure | independent
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PartyGift where
  | money | promise | transfer | paidServices | volunteer | fund
  deriving Repr, DecidableEq, ToJson, FromJson
structure CampaignFiling where
  election : California.Date
  eligibility : California.Date
  commissionAction : California.Date
  auditNotice : California.Date
  qualifiedUsesIncludingLoans : Nat
  receivedCents : Nat
  improperUseCents : Nat
  withheldCents : Nat
  kickbackAcceptedCents : Nat
  daysLegislative : Nat
  captionCertification : Bool
  evidenceOfOffenseIncludingIntent : Bool
  receiptCertified : Bool
  eligibleImplementationPlaintiff : Bool
  expenseForCandidate : Bool
  legalExpense : Bool
  assignedToCandidate : Bool
  ruleProposalSent : Bool
  disapproval : Bool
  finding : CampaignViolation
  deriving Repr, ToJson, FromJson

structure Ticket where
  race : Checkoff.Campaign
  filing : CampaignFiling
  nominationOrLatestMajor : California.Date
  expenseDate : California.Date
  earlierPurchaseUsedWithin : Bool
  nominatedMajor : Bool
  activeMultistate : Bool
  personalCertification : Bool
  ballotStates : Nat
  qualifiedCostsWhileActive : Nat
  majorImproperGiftsExcludingOverlapCents : Nat
  currentConventionBalanceCents : Nat
  deriving Repr, ToJson, FromJson

structure NominationRace where
  file : Checkoff.Primary
  filing : CampaignFiling
  partyConvention : Bool
  electionGroupEligibleLater : Bool
  priorEligibleCostsOnly : Bool
  nomination : California.Date
  lastMajorEnd : California.Date
  paymentDate : California.Date
  secondGroupedDate : Option California.Date
  firstBallotBps : List Nat
  secondBallotBps : List Nat
  laterBallotBps : List Nat
  costs : Nat
  totalDepositsCents : Nat
  finalBalanceCents : Nat
  priorCostsCents : Nat
  gift : PartyGift
  deriving Repr, ToJson, FromJson

structure CampaignMoney where
  periodStart : California.Date
  periodEnd : California.Date
  eligible : Bool
  costQualified : Bool
  entitlementCents : Nat
  unreleasedCents : Nat
  paymentNowCents : Nat
  surplusCents : Nat
  auditCents : Nat
  certifyBy : California.Date
  courtReviewBy : California.Date
  notifyBy : California.Date
  fineCeilingDollars : Nat
  prisonCeilingMonths : Nat
  extraPaymentCents : Nat
  deriving Repr, DecidableEq, ToJson

-- Independent political expenditures excluded after FEC v. NCPAC.
-- The listed Title 26 maxima are distinct from 18 USC 3571.
def campaignPenalty (nomination : Bool) (q : CampaignFiling) : Nat × Nat :=
  if !q.evidenceOfOffenseIncludingIntent then (0,0) else
    match q.finding with
    | .spend => if nomination then (25000,60) else (5000,12)
    | .disclosure | .excessGifts => if nomination then (0,0) else (5000,12)
    | .misuse | .missingReport | .falseReport | .kickback => (10000,60)
    | _ => (0,0)

def settledCampaign (q : CampaignFiling) (nomination : Bool)
    (first last : California.Date) (eligible expense release : Bool) (cents surplus otherAudit : Nat) : CampaignMoney :=
  let due := if eligible then cents else 0
  let withheld := min due q.withheldCents
  let endDate := if nomination then last else q.election
  let limit := Procedure.months endDate 36
  let audit := (q.receivedCents-due)+q.improperUseCents+otherAudit
  let payback := if q.auditNotice.stamp > limit.stamp then 0 else
    if nomination then audit else min q.receivedCents audit
  let penalty := campaignPenalty nomination q
  ⟨first,last,eligible,expense,due,withheld,
    if q.receiptCertified && release then due-withheld-q.receivedCents else 0,
    surplus,payback,California.Statute.plusDays 10 q.eligibility,
    California.Statute.plusDays 30 q.commissionAction,limit,penalty.1,penalty.2,
    if q.finding == .kickback && penalty.1 != 0 then q.kickbackAcceptedCents*5/4 else 0⟩

def electionParty (x : Ticket) := Checkoff.categorize x.race.priorPartyVotes x.race.priorTotal
def ticketMoney (x : Ticket) : CampaignMoney :=
  let q := x.filing
  let m := x.race
  let sept : California.Date := ⟨q.election.year,9,1⟩
  let convention := x.nominationOrLatestMajor
  let start := if convention.stamp < sept.stamp then convention else sept
  let stop := California.Statute.plusDays 30 q.election
  let party := electionParty x
  let eligible := (x.ballotStates ≥ 10 || (party == .major && x.nominatedMajor)) &&
    Checkoff.ok m && x.personalCertification && q.captionCertification
  let cost := q.expenseForCandidate && q.legalExpense && q.assignedToCandidate &&
    x.expenseDate.stamp ≤ stop.stamp && (x.expenseDate.stamp ≥ start.stamp || x.earlierPurchaseUsedWithin)
  let proportion := Checkoff.statutoryAmount m
  let full := 100*proportion.1/proportion.2
  let due := if x.activeMultistate then full else min full (100*x.qualifiedCostsWhileActive)
  let surplus := if x.activeMultistate then 0 else q.receivedCents-100*q.qualifiedUsesIncludingLoans
  let other := 100*(m.qualifiedCosts-m.applicableFullPayment)+
    (if party == .major then x.majorImproperGiftsExcludingOverlapCents else 0)
  settledCampaign q false start stop eligible cost true due surplus other

def lowPartyVotes (l : List Nat) := !l.isEmpty && l.all (· < 1000)

-- Each list groups the qualifying primaries on one date. Percentages are floored
-- to whole basis points before comparison to integer statutory thresholds.
def afterLowVotes (x : NominationRace) : Bool :=
  !x.file.qualifiesForReinstatement &&
   (x.file.suspendedAfterTwoLowVotePrimaries ||
    (lowPartyVotes x.firstBallotBps && lowPartyVotes x.secondBallotBps &&
     x.secondGroupedDate.any (fun d => (California.Statute.plusDays 30 d).stamp < x.paymentDate.stamp))) &&
   !(x.electionGroupEligibleLater && x.laterBallotBps.any (· ≥ 2000))

def nominationMoney (x : NominationRace) : CampaignMoney :=
  let q := x.filing
  let p := x.file
  let active := !p.otherTermination && !afterLowVotes x
  let eligible := Checkoff.enough p && p.agreedInWritingAndCertifiedUnder9033aAndb &&
    q.captionCertification && (active || x.priorEligibleCostsOnly)
  let full := Checkoff.entitlementCents p
  let first : California.Date := ⟨q.election.year,1,1⟩
  let last := Checkoff.nominationEnd x.partyConvention x.nomination x.lastMajorEnd
  let surplus := x.finalBalanceCents*q.receivedCents/x.totalDepositsCents
  let due := if active then full else min full x.priorCostsCents
  settledCampaign q true first last eligible (q.expenseForCandidate && q.legalExpense && q.assignedToCandidate)
    (x.paymentDate.stamp ≥ first.stamp) due surplus 0

inductive PresidentialRace where
  | general (ticket : Ticket)
  | primary (race : NominationRace)
  deriving Repr, ToJson, FromJson

def presidentialMoney : PresidentialRace → Option CampaignMoney
  | .general x => do
    let m := x.race
    guard (m.priorTotal != 0 && m.currentTotal != 0 && Checkoff.denominator m != 0 &&
      m.priorPartyVotes ≤ m.priorTotal && m.allVotesOfReturningCandidate ≤ m.priorTotal &&
      m.currentVotes ≤ m.currentTotal && m.currentMajorSum ≤ m.currentTotal &&
      m.priorMajorSum ≤ m.priorTotal && m.priorMajors > 0 && m.currentMajors > 0)
    return ticketMoney x
  | .primary x => do
    guard ((Checkoff.matchPrimary x.file).toOption.isSome && x.filing.receivedCents ≤ x.totalDepositsCents &&
      x.finalBalanceCents ≤ x.totalDepositsCents &&
      (x.firstBallotBps ++ x.secondBallotBps ++ x.laterBallotBps).all (· ≤ 10000))
    return nominationMoney x

def eligibleCampaign : CampaignFiling :=
  ⟨⟨2024,11,5⟩,⟨2024,7,10⟩,⟨2024,7,11⟩,⟨2025,2,28⟩,440,55000,1000,0,0,30,
    true,false,true,true,true,true,true,true,false,.none⟩

def minorTicket : Ticket :=
  ⟨⟨100,8,0,false,80,2,10,100,80,2,5000,1100,100,true,true,true⟩,eligibleCampaign,
    ⟨2024,8,25⟩,⟨2024,10,29⟩,false,false,true,true,12,1100,0,0⟩

def nominatedTicket : NominationRace :=
  ⟨Checkoff.donors 20 1,eligibleCampaign,true,true,false,⟨2024,7,25⟩,⟨2024,8,25⟩,
    ⟨2024,7,12⟩,some ⟨2024,5,10⟩,[909,999],[999],[2000],28000,110000,1000,30000,.money⟩

theorem receipt_limit_and_new_support :
    (ticketMoney minorTicket).entitlementCents = 100000 ∧
    (nominationMoney nominatedTicket).eligible ∧
    (nominationMoney nominatedTicket).surplusCents = 500 ∧
    !(nominationMoney {nominatedTicket with laterBallotBps := [1999]}).eligible := by
  decide +kernel

def ticketTermsRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let major := electionParty x == .major
  let minor := electionParty x == .minor
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf true "Presidential election, FEC and Fund"],
   [ok q.assignedToCandidate],
   [ok (x.activeMultistate && ((major && x.nominatedMajor) || x.ballotStates ≥ 10))],
   [traceIf true "Presidential election, FEC and Fund"],
   [ok v.eligible],
   [traceIf true "Presidential election, FEC and Fund"],
   [ok major],
   [ok minor],
   [ok (!major && !minor)],
   [ok q.assignedToCandidate],
   [traceIf true "Presidential election, FEC and Fund"],
   [ok v.costQualified],
   [ok q.expenseForCandidate],
   [ok (x.expenseDate.stamp ≤ v.periodEnd.stamp && (v.periodStart.stamp ≤ x.expenseDate.stamp || x.earlierPurchaseUsedWithin))],
   [ok q.legalExpense],
   [ok q.assignedToCandidate],
   [dateIf true v.periodEnd],
   [dateIf major v.periodStart],
   [dateIf (!major) v.periodStart]]

def ticketEligibleRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let m := x.race
  let major := electionParty x == .major
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let due (b : Bool) := pay b v.entitlementCents

  List.flatten
    [[[ok v.eligible],
      [ok m.evidenceAndRecordsPromised],
      [ok m.evidenceAndRecordsPromised],
      [ok m.agreedToAuditAndRepayment]],
     List.replicate 4 [ok (major && m.writtenExpenseAndContributionCertificationsOfAppropriateClass)],
     List.replicate 4 [ok (!major && m.writtenExpenseAndContributionCertificationsOfAppropriateClass)],
     [[due (!x.activeMultistate)],
      [due (!x.activeMultistate)],
      [pay (!x.activeMultistate) v.surplusCents],
      [ok q.captionCertification]]]

def ticketEntitledRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let m := x.race
  let costs := m.qualifiedCosts
  let major := electionParty x == .major
  let minor := electionParty x == .minor
  let q := x.filing
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let due (b : Bool) := pay b v.entitlementCents

  List.flatten
    [[[due v.eligible],
      [due (major && v.eligible)],
      [due (minor && v.eligible)],
      [due (!major && m.eligibleExtraPriorRule && v.eligible)],
      [due (!major && v.eligible && 20*m.currentVotes ≥ m.currentTotal)],
      [val (!major) (Checkoff.cap m)],
      [val (!major) (costs-m.relevantOutsideContributions)],
      [val (!major) (m.applicableFullPayment-m.relevantOutsideContributions)]],
     List.replicate 3 [val v.eligible q.qualifiedUsesIncludingLoans],
     [[val x.personalCertification 50000],
      [val x.personalCertification 50000]]]

def ticketCertificateRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let q := x.filing

  [[dateIf v.eligible v.certifyBy],
   [traceIf q.receiptCertified "Final subject to audit and judicial review"]]

def ticketPaymentRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let q := x.filing
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[checkIf true "Presidential Election Campaign Fund and §6096"],
   [pay q.receiptCertified v.paymentNowCents],
   [pay (q.withheldCents > 0) v.unreleasedCents]]

def ticketAuditRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let m := x.race
  let costs := m.qualifiedCosts
  let major := electionParty x == .major
  let q := x.filing
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let audit (b : Bool) := pay b v.auditCents

  [[audit true],
   [pay true (q.receivedCents-v.entitlementCents)],
   [val true (costs-m.applicableFullPayment)],
   [pay major x.majorImproperGiftsExcludingOverlapCents],
   [pay true q.improperUseCents],
   [val true q.qualifiedUsesIncludingLoans],
   [val true q.qualifiedUsesIncludingLoans],
   [pay true q.improperUseCents],
   [audit true],
   [dateIf true v.notifyBy],
   [audit true]]

def conventionSunsetRows (x : Ticket) : TradeRows :=
  let major := electionParty x == .major
  let minor := electionParty x == .minor
  let ended := decide (x.filing.election.stamp ≥ 20140403)
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  List.flatten
    [[[checkIf (!ended) "Historical convention account, payment and use limits"],
      [ok (!ended && major)],
      [ok (!ended && minor)]],
     List.replicate 6 [checkIf (!ended) "Historical convention account, payment and use limits"],
     [[ok (!ended && major)],
      [ok (!ended && minor)]],
     List.replicate 6 [checkIf (!ended) "Historical convention account, payment and use limits"],
     [[dateIf ended ⟨2014,4,3⟩],
      [pay ended 0],
      [pay ended x.currentConventionBalanceCents]]]

def ticketReportRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let m := x.race
  let costs := m.qualifiedCosts
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[traceIf true "Report to Congress as Senate document"],
   [val true costs],
   [pay q.receiptCertified v.entitlementCents],
   [pay true v.auditCents],
   [traceIf true "Report to Congress as Senate document"],
   [traceIf true "FEC rulemaking"],
   [ok q.ruleProposalSent],
   [ok (q.ruleProposalSent && !q.disapproval && q.daysLegislative ≥ 30)],
   [countIf true q.daysLegislative],
   [traceIf true "FEC rulemaking"]]

def ticketProceedingRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[traceIf true "Counsel, defense and appellate authority"],
   [pay (v.auditCents > 0) v.auditCents],
   [traceIf true "Declaratory or injunctive relief, three judges on application"],
   [traceIf true "Counsel, defense and appellate authority"]]

def ticketReviewRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let q := x.filing

  [[dateIf true v.courtReviewBy],
   [countIf q.eligibleImplementationPlaintiff 3],
   [countIf q.eligibleImplementationPlaintiff 3]]

def ticketSanctionsRows (x : Ticket) : TradeRows :=
  let v := ticketMoney x
  let major := electionParty x == .major
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let offense (a : CampaignViolation) := q.finding == a && q.evidenceOfOffenseIncludingIntent
  let fine (a : CampaignViolation) := val (offense a) v.fineCeilingDollars
  let prison (a : CampaignViolation) := countIf (offense a) v.prisonCeilingMonths

  List.flatten
    [[[fine .spend, prison .spend],
      [fine .spend, prison .spend],
      [ok (major && offense .excessGifts)],
      [ok (!major && offense .excessGifts)],
      [fine .excessGifts, prison .excessGifts],
      [fine .misuse, prison .misuse],
      [val true q.qualifiedUsesIncludingLoans],
      [val true q.qualifiedUsesIncludingLoans],
      [fine .misuse, prison .misuse],
      [prison .falseReport, prison .missingReport],
      [fine .falseReport],
      [fine .missingReport],
      [prison .falseReport, prison .missingReport],
      [fine .kickback, prison .kickback],
      [fine .kickback, prison .kickback],
      [pay (offense .kickback) v.extraPaymentCents]],
     List.replicate 3 [traceIf (q.finding == .independent) "Independent expenditures protected, FEC v. NCPAC"],
     [[fine .disclosure, prison .disclosure],
      [fine .disclosure, prison .disclosure]]]

def nominationTermsRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let m := x.file
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf true "Nomination, FEC and matching account"],
   [ok q.assignedToCandidate],
   [ok (!m.otherTermination)],
   [traceIf true "Nomination, FEC and matching account"],
   [ok (x.gift != .fund && x.gift != .volunteer)],
   [ok (x.gift == .money)],
   [ok (x.gift == .promise)],
   [ok (x.gift == .transfer)],
   [ok (x.gift == .paidServices)],
   [ok (x.gift == .volunteer || x.gift == .fund)],
   [ok (x.gift == .volunteer)],
   [ok (x.gift == .fund)],
   [traceIf true "Nomination, FEC and matching account"],
   [dateIf true v.periodStart, dateIf true v.periodEnd],
   [traceIf true "Nomination, FEC and matching account"],
   [ok q.assignedToCandidate],
   [ok v.costQualified],
   [ok q.expenseForCandidate],
   [ok q.legalExpense],
   [ok q.assignedToCandidate],
   [countIf true (m.groups.map Checkoff.States.distinctStates).sum]]

def nominationEligibleRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let m := x.file
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let due (b : Bool) := pay b v.entitlementCents

  List.flatten
    [List.replicate 7 [ok (m.agreedInWritingAndCertifiedUnder9033aAndb && q.captionCertification)],
     [[countIf true (m.groups.map Checkoff.support).sum, ok (Checkoff.enough m)],
      [val true 250],
      [ok (!v.eligible)],
      [ok m.otherTermination],
      [ok (afterLowVotes x)],
      [due x.priorEligibleCostsOnly],
      [ok (lowPartyVotes x.firstBallotBps && lowPartyVotes x.secondBallotBps)],
      [ok (m.qualifiesForReinstatement && !m.otherTermination)],
      [due (x.electionGroupEligibleLater && x.laterBallotBps.any (· ≥ 2000))]]]

def nominationPayRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let m := x.file
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let due (b : Bool) := pay b v.entitlementCents

  [[due v.eligible],
   [ratioIf true m.applicableNationalExpenseLimitDollars 2]]

def campaignPersonalRows (x : NominationRace) : TradeRows :=
  let m := x.file
  let costs := x.costs
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok (Checkoff.expenseBar m.personalFamilyFundsSpentDollars costs m.applicableNationalExpenseLimitDollars q.evidenceOfOffenseIncludingIntent)],
   [val true m.personalFamilyFundsSpentDollars]]

def nominationCertificateRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let q := x.filing

  [[dateIf v.eligible v.certifyBy],
   [traceIf q.receiptCertified "Final subject to audit and judicial review"]]

def nominationAccountRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let q := x.filing
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[checkIf v.eligible "Available after §9006 and §9008 priority"],
   [pay q.receiptCertified v.paymentNowCents]]

def nominationAuditRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let q := x.filing
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let audit (b : Bool) := pay b v.auditCents

  [[audit true],
   [pay true (q.receivedCents-v.entitlementCents)],
   [pay true q.improperUseCents],
   [val true q.qualifiedUsesIncludingLoans],
   [val true q.qualifiedUsesIncludingLoans],
   [pay true q.improperUseCents],
   [dateIf true (Procedure.months v.periodEnd 6), pay true v.surplusCents],
   [dateIf true v.notifyBy],
   [audit true]]

def nominationReportRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let costs := x.costs
  let q := x.filing
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[traceIf true "Report to Congress as Senate document"],
   [val true costs],
   [pay q.receiptCertified v.entitlementCents],
   [pay true v.auditCents],
   [traceIf true "Report to Congress as Senate document"],
   [traceIf true "FEC rulemaking"],
   [ok q.ruleProposalSent],
   [ok (q.ruleProposalSent && !q.disapproval && q.daysLegislative ≥ 30)],
   [countIf true q.daysLegislative],
   [traceIf true "FEC rulemaking"]]

def nominationProceedingsRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[traceIf true "Counsel, defense and appellate authority"],
   [pay (v.auditCents > 0) v.auditCents],
   [traceIf true "Injunctive relief"],
   [traceIf true "Counsel, defense and appellate authority"]]

def nominationReviewRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x

  [[dateIf true v.courtReviewBy],
   [checkIf true "5 USC chapter 7"]]

def nominationSanctionsRows (x : NominationRace) : TradeRows :=
  let v := nominationMoney x
  let q := x.filing
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let offense (a : CampaignViolation) := q.finding == a && q.evidenceOfOffenseIncludingIntent
  let fine (a : CampaignViolation) := val (offense a) v.fineCeilingDollars
  let prison (a : CampaignViolation) := countIf (offense a) v.prisonCeilingMonths

  [[fine .spend, prison .spend],
   [fine .misuse, prison .misuse],
   [val true q.qualifiedUsesIncludingLoans],
   [val true q.qualifiedUsesIncludingLoans],
   [fine .misuse, prison .misuse],
   [prison .falseReport, prison .missingReport],
   [fine .falseReport],
   [fine .missingReport],
   [prison .falseReport, prison .missingReport],
   [fine .kickback, prison .kickback],
   [fine .kickback, prison .kickback],
   [pay (offense .kickback) v.extraPaymentCents]]

def electionFundingCalcRule (k : String) (x : PresidentialRace) : Option (Resolution CampaignMoney) := do
  let ok : Bool := match x with
    | .general _ => k == "US:9002" || k == "US:9003" || k == "US:9004" || k == "US:9005" || k == "US:9006" || k == "US:9007" || k == "US:9008" || k == "US:9009" || k == "US:9010" || k == "US:9011" || k == "US:9012"
    | .primary _ => k == "US:9032" || k == "US:9033" || k == "US:9034" || k == "US:9035" || k == "US:9036" || k == "US:9037" || k == "US:9038" || k == "US:9039" || k == "US:9040" || k == "US:9041" || k == "US:9042"
  guard ok
  let r ← presidentialMoney x
  return .onlyWhen true r r

theorem electionFundingCalc_exact (k : String) (x : PresidentialRace) (r : CampaignMoney) :
    resolve (electionFundingCalcRule k) x = some r ↔ permits (electionFundingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ElectionFundingQuestion where
  | ticketTerms (facts : Ticket)
  | ticketEligible (facts : Ticket)
  | ticketEntitled (facts : Ticket)
  | ticketCertificate (facts : Ticket)
  | ticketPayment (facts : Ticket)
  | ticketAudit (facts : Ticket)
  | conventionSunset (facts : Ticket)
  | ticketReport (facts : Ticket)
  | ticketProceeding (facts : Ticket)
  | ticketReview (facts : Ticket)
  | ticketSanctions (facts : Ticket)
  | nominationTerms (facts : NominationRace)
  | nominationEligible (facts : NominationRace)
  | nominationPay (facts : NominationRace)
  | campaignPersonal (facts : NominationRace)
  | nominationCertificate (facts : NominationRace)
  | nominationAccount (facts : NominationRace)
  | nominationAudit (facts : NominationRace)
  | nominationReport (facts : NominationRace)
  | nominationProceedings (facts : NominationRace)
  | nominationReview (facts : NominationRace)
  | nominationSanctions (facts : NominationRace)
  deriving Repr, ToJson, FromJson

def electionFundingPlan : ElectionFundingQuestion → Plan TradeEffect
  | .ticketTerms x => ⟨"US:9002",ticketTermsRows x⟩
  | .ticketEligible x => ⟨"US:9003",ticketEligibleRows x⟩
  | .ticketEntitled x => ⟨"US:9004",ticketEntitledRows x⟩
  | .ticketCertificate x => ⟨"US:9005",ticketCertificateRows x⟩
  | .ticketPayment x => ⟨"US:9006",ticketPaymentRows x⟩
  | .ticketAudit x => ⟨"US:9007",ticketAuditRows x⟩
  | .conventionSunset x => ⟨"US:9008",conventionSunsetRows x⟩
  | .ticketReport x => ⟨"US:9009",ticketReportRows x⟩
  | .ticketProceeding x => ⟨"US:9010",ticketProceedingRows x⟩
  | .ticketReview x => ⟨"US:9011",ticketReviewRows x⟩
  | .ticketSanctions x => ⟨"US:9012",ticketSanctionsRows x⟩
  | .nominationTerms x => ⟨"US:9032",nominationTermsRows x⟩
  | .nominationEligible x => ⟨"US:9033",nominationEligibleRows x⟩
  | .nominationPay x => ⟨"US:9034",nominationPayRows x⟩
  | .campaignPersonal x => ⟨"US:9035",campaignPersonalRows x⟩
  | .nominationCertificate x => ⟨"US:9036",nominationCertificateRows x⟩
  | .nominationAccount x => ⟨"US:9037",nominationAccountRows x⟩
  | .nominationAudit x => ⟨"US:9038",nominationAuditRows x⟩
  | .nominationReport x => ⟨"US:9039",nominationReportRows x⟩
  | .nominationProceedings x => ⟨"US:9040",nominationProceedingsRows x⟩
  | .nominationReview x => ⟨"US:9041",nominationReviewRows x⟩
  | .nominationSanctions x => ⟨"US:9042",nominationSanctionsRows x⟩

abbrev electionFundingRule := readPlan electionFundingPlan
theorem electionFunding_cases (k : String) (x : ElectionFundingQuestion) (v : Judgments TradeEffect) :
    resolve (electionFundingRule k) x = some v ↔ permits (electionFundingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
