import TaxLaw.SelfDealingExemptions
import TaxLaw.FoundationCashUse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open CharityDuty (Payment Expenditure Spending)

inductive GrantBasis where
  | ordinary | individualOther | scholarship | publicPrize | specificGoal
  | public501 | eligibleSupporting | exemptOperating | otherOrganization
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CampaignSupport where
  | none | speech | travel | survey | publicity | otherBenefit
  deriving Repr, DecidableEq, ToJson, FromJson

structure VoterOrganization where
  exempt501c3 : Bool := false
  nonpartisanAcrossElections : Bool := false
  states : Nat := 0
  incomeExpendedDirectlyBP : Nat := 0
  eligibleSupportBPOverFiveYears : Nat := 0
  largestSingleOrRelatedExemptSupportBP : Nat := 0
  investmentSupportBP : Nat := 0
  noElectionOrGeographicConditions : Bool := false
  deriving Repr, ToJson, FromJson

def VoterOrganization.protected (s : VoterOrganization) :=
  s.exempt501c3 && s.nonpartisanAcrossElections && s.states≥5 && s.incomeExpendedDirectlyBP≥8500 &&
    s.eligibleSupportBPOverFiveYears≥8500 && s.largestSingleOrRelatedExemptSupportBP≤2500 &&
    s.investmentSupportBP≤5000 && s.noElectionOrGeographicConditions

structure FoundationExpense where
  privateFoundation : Bool := true
  otherwiseExempt501c3 : Bool
  amount : Nat
  clock : EventClock
  officerManager : Bool := false
  employeeManager : Bool := false
  campaignIntervention : Bool := false
  candidatePromotionPurpose : Bool := false
  candidateExpense : CampaignSupport := .none
  influenceThroughPublic : Bool := false
  influenceThroughOfficials : Bool := false
  nonpartisanStudy : Bool := false
  protectsOwnStatusBeforeLegislature : Bool := false
  electionOrVoterRegistration : Bool := false
  voterOrganization : Option VoterOrganization := none
  outside170Purpose : Bool := false
  grant : GrantBasis := .ordinary
  objectiveNondiscriminatory : Bool := false
  approvedInAdvance : Bool := false
  monitored : Bool := false
  fullReportsReceived : Bool := false
  detailedReportsToIRS : Bool := false
  missingReportsOnlyNowObtainedAndMade : Bool := false
  fullyRecoveredOrMaxRecoveryAndAdditionalCure : Bool := false
  safeguardsAgainstPoliticalSpending : Bool := false
  deriving Repr, ToJson, FromJson

def FoundationExpense.promotion (x : FoundationExpense) :=
  x.candidatePromotionPurpose && x.candidateExpense != .none

def FoundationExpense.political (x : FoundationExpense) :=
  x.otherwiseExempt501c3 && (x.campaignIntervention || x.promotion)

def FoundationExpense.individual (x : FoundationExpense) :=
  [GrantBasis.individualOther,.scholarship,.publicPrize,.specificGoal].contains x.grant

def FoundationExpense.outgoing (x : FoundationExpense) : Payment :=
  if x.grant==.ordinary then .other
  else if x.individual then
    .grantToIndividualForTravelStudy x.objectiveNondiscriminatory x.approvedInAdvance (x.grant != .individualOther)
  else .grantToOrganization (x.grant != .otherOrganization || x.voterOrganization.any (·.protected))
    x.monitored x.fullReportsReceived x.detailedReportsToIRS

def FoundationExpense.lobby (x : FoundationExpense) :=
  !x.nonpartisanStudy && (x.influenceThroughPublic ||
    (x.influenceThroughOfficials && !x.protectsOwnStatusBeforeLegislature))

def FoundationExpense.impermissibleElection (x : FoundationExpense) :=
  (x.electionOrVoterRegistration || x.campaignIntervention || x.promotion) &&
    !(x.voterOrganization.any (·.protected))

def FoundationExpense.cured (x : FoundationExpense) :=
  if x.political then x.fullyRecoveredOrMaxRecoveryAndAdditionalCure && x.safeguardsAgainstPoliticalSpending
  else x.fullyRecoveredOrMaxRecoveryAndAdditionalCure ||
    (x.missingReportsOnlyNowObtainedAndMade && x.monitored && x.grant==.otherOrganization &&
      !x.outside170Purpose && !x.lobby && !x.impermissibleElection)

def charitableExpense (x : FoundationExpense) : Option Spending := do
  let event := if x.political then CharityDuty.Event.political else .foundationSpent
  let manager := x.officerManager || x.employeeManager
  let clock := {x.clock with
    managerParticipatedKnowingly := manager && x.clock.managerParticipatedKnowingly,
    managerRefused := manager && x.clock.managerRefused}
  let facts ← clock.facts event x.amount x.amount x.cured
  let e : Expenditure := ⟨x.privateFoundation,x.otherwiseExempt501c3,x.political,
    x.lobby,x.impermissibleElection,x.outside170Purpose,x.outgoing,facts⟩
  (CharityDuty.spending e).toOption

def politicalExpenseRows (x : FoundationExpense) : TradeRows :=
  let a := charitableExpense x
  let r := (a.filter (fun q => q.under==some 4955)).bind (·.levy)
  let yes := r.isSome
  let support := fun kind => valueIf (yes && x.promotion && x.candidateExpense==kind) x.amount
  let manager := chargeRow r (·.managersRemainingCents)
  twoTierRows r ++ managerLimitRows r .political ++
  [[valueIf yes x.amount],[valueIf (yes && x.campaignIntervention) x.amount],[valueIf (yes && x.promotion) x.amount],
   [support .speech],[support .travel],[support .survey],[support .publicity],[support .otherBenefit],
   [traceIf (a.any (·.alsoBar4958)) "No 4945 or 4958 charge for this expense"],[valueIf yes x.amount],
   [traceIf x.otherwiseExempt501c3 "501(c)(3) apart from political spending"],[manager],
   [traceIf x.officerManager "Officer or equivalent"],[traceIf x.employeeManager "Employee with authority"],
   [eventDateRow (if x.cured then x.clock.observed x.clock.cure else none)]] ++ taxablePeriodRows x.clock false

def foundationExpenseRows (x : FoundationExpense) : TradeRows :=
  let a := charitableExpense x
  let r := (a.filter (fun q => q.under==some 4945)).bind (·.levy)
  let cost := valueIf r.isSome x.amount
  let tax := fun b => valueIf (r.isSome && b) x.amount
  let g := x.grant
  let granted := CharityDuty.qualifiedGrant x.outgoing
  let matchGrant := fun k => valueIf (granted && g==k) x.amount
  let reported := x.monitored && x.fullReportsReceived && x.detailedReportsToIRS
  let v := x.voterOrganization.getD {}
  let civic := traceIf v.protected "Protected voter registration organization"
  let organization := g != .ordinary && !x.individual
  twoTierRows r ++ managerLimitRows r .foundationSpent ++
   [[cost],[tax x.lobby],[tax x.impermissibleElection],[tax (x.individual && !granted)],
    [tax (organization && !granted)],[valueIf (organization && granted) x.amount],
    [matchGrant .public501],[matchGrant .eligibleSupporting],[matchGrant .exemptOperating],
    [traceIf reported "Expenditure responsibility met"],[tax x.outside170Purpose],[tax x.lobby],
    [tax (x.lobby && x.influenceThroughPublic)],[tax (x.lobby && x.influenceThroughOfficials)],
    [traceIf (x.nonpartisanStudy || x.protectsOwnStatusBeforeLegislature) "Check lobbying exception"],
    [civic],[traceIf v.exempt501c3 "Exempt organization"],[countIf v.nonpartisanAcrossElections v.states],
    [ratioIf v.protected v.incomeExpendedDirectlyBP 10000],[ratioIf v.protected v.eligibleSupportBPOverFiveYears 10000],
    [traceIf v.noElectionOrGeographicConditions "Unrestricted registration funds"],[civic],
    [valueIf (granted && x.individual) x.amount],[matchGrant .scholarship],[matchGrant .publicPrize],
    [matchGrant .specificGoal],[traceIf reported "Responsibility satisfied"],[traceIf x.monitored "Monitor use"],
    [traceIf x.fullReportsReceived "Grantee reports"],[traceIf x.detailedReportsToIRS "Report to Secretary"],
    [cost],[eventDateRow (if x.cured then x.clock.observed x.clock.cure else none)]] ++ taxablePeriodRows x.clock false

def politicalGrant (campaign : Bool) : FoundationExpense := {
  otherwiseExempt501c3 := true,amount := 50000,clock := foundationClock,grant := .otherOrganization,
  monitored := true,fullReportsReceived := true,officerManager := true,
  campaignIntervention := campaign,missingReportsOnlyNowObtainedAndMade := true}

theorem campaign_preempts_other_expenditure_tax :
    ((charitableExpense (politicalGrant true)).bind (·.under)) = some 4955 ∧
    ((charitableExpense (politicalGrant false)).bind (·.under)) = some 4945 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
