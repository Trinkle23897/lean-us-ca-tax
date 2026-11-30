import TaxLaw.IndustryBenefitLimits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive PoliticalPayee where
  | party | partyCommittee | organizationActivelyInfluencingPublicElections271
  | candidate | other
  deriving DecidableEq, Repr, ToJson, FromJson

inductive PoliticalTicket where
  | partyConventionProgramAd | otherPublicationAd | dinnerOrProgram
  | inauguralBallGalaParadeOrConcert | similarEvent | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure PoliticalOutlay where
  who : PoliticalPayee
  reason : PoliticalTicket
  anyIntendedOrActualBenefitDirectOrIndirect : Bool
  mayFurtherCandidacy : Bool
  inOrdinaryNonOfficeTrade : Bool
  similarEventIdentifiedWithRecipient : Bool
  amountOtherwiseDeductible : Nat
  deriving Repr, ToJson, FromJson

def politicalParty (x : PoliticalOutlay) :=
  x.who != .candidate && x.who != .other
def politicalBenefit (x : PoliticalOutlay) :=
  x.anyIntendedOrActualBenefitDirectOrIndirect &&
    (politicalParty x || (x.who == .candidate && x.mayFurtherCandidacy && !x.inOrdinaryNonOfficeTrade))
def politicalBar (x : PoliticalOutlay) :=
  match x.reason with
  | .otherPublicationAd | .dinnerOrProgram => politicalBenefit x
  | .partyConventionProgramAd | .inauguralBallGalaParadeOrConcert => true
  | .similarEvent => x.similarEventIdentifiedWithRecipient && (x.who != PoliticalPayee.other)
  | .other => false

def politicalRows (x : PoliticalOutlay) : List EstimateLine :=
  let block := politicalBar x
  let candidate := x.who == .candidate
  [taxLine block "Disallow this outlay under §276." ++ baseLine block x.amountOtherwiseDeductible,
   taxLine (block && (x.reason == .partyConventionProgramAd || x.reason == .otherPublicationAd)) "Political advertisement.",
   taxLine (block && x.reason == .dinnerOrProgram) "Political admission.",
   taxLine (block && (x.reason == .similarEvent || x.reason == .inauguralBallGalaParadeOrConcert)) "Inaugural or identified event.",
   taxLine (x.who != .other) "Apply the party and candidate definitions.",
   taxLine (politicalParty x) "Treat as a political party.",
   taxLine (x.who == .party) "Party itself.",
   taxLine (x.who == .partyCommittee) "Party committee at any level.",
   taxLine (x.who == .organizationActivelyInfluencingPublicElections271)
     "Section 271 activities count regardless of election results or incorporation.",
   taxLine (candidate && politicalBenefit x) "Proceeds benefit a candidate.",
   taxLine (candidate && x.mayFurtherCandidacy) "Possible direct or indirect candidacy use.",
   taxUnless candidate x.inOrdinaryNonOfficeTrade "Outside ordinary non-office business receipts.",
   taxLine true "Apply §274 separately to otherwise deductible entertainment."]

theorem political_ordinary_business (x : PoliticalOutlay) (c : x.who = .candidate)
    (b : x.inOrdinaryNonOfficeTrade) :
    politicalBenefit x = false ∧
    politicalBar {x with reason:=.partyConventionProgramAd} := by
  simp [politicalBenefit,politicalParty,politicalBar,c,b]

inductive TerminalSource where
  | regularRailServices | otherUseOfRailFacility | railroadOperations | usMail | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure TerminalItem where
  source : TerminalSource
  thirdPartyFacilityPrimarilyRail : Bool
  substantialAdditionAfterEnactment : Bool
  additionSeparatelyPrimarilyRail : Bool
  includedInRelatedServiceComputation : Bool
  dischargedByCredit : Nat
  waivedChargeDueToRelatedIncome : Nat
  deriving Repr, ToJson, FromJson

def terminalSource (t : TerminalItem) :=
  match t.source with
  | .other => false
  | .otherUseOfRailFacility =>
    if t.substantialAdditionAfterEnactment then t.additionSeparatelyPrimarilyRail
    else t.thirdPartyFacilityPrimarilyRail
  | _ => true

structure TerminalYear where
  domesticRailCorporation : Bool
  nonparent1504Member : Bool
  allOwnersRegulatedRailCarriers : Bool
  primaryTerminalAndSwitchingBusiness : Bool
  substantialServicesForOwners : Bool
  ownersTaxYearsAligned : Bool
  writtenAgreementAllShareholdersBeforeYear : Bool
  sourcesAndCreditsVerifiedUnderRegulations : Bool
  yearEndsAfterEnactment : Bool
  items : List TerminalItem
  maximumReductionWithoutCreatingOrIncreasingNOL : Nat
  deriving Repr, ToJson, FromJson

def terminalCompany (t : TerminalYear) :=
  t.domesticRailCorporation && !t.nonparent1504Member && t.allOwnersRegulatedRailCarriers &&
    t.primaryTerminalAndSwitchingBusiness && t.substantialServicesForOwners && t.ownersTaxYearsAligned
def terminalReady (t : TerminalYear) := terminalCompany t &&
  t.writtenAgreementAllShareholdersBeforeYear && t.sourcesAndCreditsVerifiedUnderRegulations
def terminalItems (t : TerminalYear) :=
  t.items.filter fun i => terminalSource i && i.includedInRelatedServiceComputation
def dischargedRail (t : TerminalYear) := ((terminalItems t).map TerminalItem.dischargedByCredit).sum
def waivedRail (t : TerminalYear) := ((terminalItems t).map TerminalItem.waivedChargeDueToRelatedIncome).sum
def terminalExcluded (t : TerminalYear) :=
  if terminalReady t then
    let value := dischargedRail t + waivedRail t
    if t.yearEndsAfterEnactment then min value t.maximumReductionWithoutCreatingOrIncreasingNOL else value
  else 0

theorem rail_limitation (t : TerminalYear) (dated : t.yearEndsAfterEnactment) :
    terminalExcluded t ≤ t.maximumReductionWithoutCreatingOrIncreasingNOL ∧
    (¬t.writtenAgreementAllShareholdersBeforeYear → terminalExcluded t = 0) := by
  unfold terminalExcluded
  by_cases h : terminalReady t
  · have agreement : t.writtenAgreementAllShareholdersBeforeYear := by
      simp only [terminalReady,Bool.and_eq_true] at h
      exact h.1.2
    simp [h,dated,agreement]
    omega
  · simp [h]

def terminalRows (x : TerminalYear) : List EstimateLine :=
  let a := terminalReady x
  let business := terminalCompany x
  let n := terminalExcluded x
  let kind (s : TerminalSource) :=
    numbers business ((x.items.filter fun i => terminalSource i && i.source == s).length)
  [baseLine a n ++ missingEstimate (business && !x.sourcesAndCreditsVerifiedUnderRegulations)
     "Confirm connected services, credits, actual income, NOL room and shareholder allocations.",
   taxLine a "Omit the permitted amount from receipts and accruals.",
   baseLine a (dischargedRail x),baseLine a (waivedRail x),
   taxLine (a && n > 0) "Preserve otherwise allowable deductions on the permitted amount.",
   baseLine (a && x.yearEndsAfterEnactment) (dischargedRail x+waivedRail x-n),
   taxLine (a && n > 0) "Each shareholder disregards receipts and payments corresponding to the permitted amount.",
   taxUnless business (!x.writtenAgreementAllShareholdersBeforeYear) "Advance written agreement among all shareholders.",
   taxLine business "Apply terminal definitions.",
   taxLine business "Qualifies as a terminal railroad corporation.",
   taxLine x.allOwnersRegulatedRailCarriers "All shareholders are covered carriers.",
   taxLine x.primaryTerminalAndSwitchingBusiness "Qualifying principal business.",
   taxLine x.substantialServicesForOwners "Substantial services to shareholders.",
   taxLine x.ownersTaxYearsAligned "Matching beginning or ending day for each shareholder.",
   numbers business (x.items.filter terminalSource).length,
   kind .regularRailServices,kind .otherUseOfRailFacility,kind .railroadOperations,kind .usMail,
   taxLine (business && x.items.any TerminalItem.substantialAdditionAfterEnactment)
     "Classify each substantial later addition separately for the third-party primary use test.",
   numbers a (terminalItems x).length,
   taxLine true "The Secretary prescribes implementing regulations."]

end TaxLaw.IncomeDeductionsLaw
