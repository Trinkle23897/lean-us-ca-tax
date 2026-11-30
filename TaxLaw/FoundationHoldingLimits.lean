import TaxLaw.ExemptEventClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

inductive PortfolioHolder where
  | privateFund | daf | typeIIRestrictedGift | supportingNonintegratedIII
  | otherSupporting | trustCharitable | trustSplitLimited | trustSplitOther
  deriving Repr, DecidableEq, ToJson, FromJson

def PortfolioHolder.supporting (f : PortfolioHolder) :=
  f==.supportingNonintegratedIII || f==.typeIIRestrictedGift

def PortfolioHolder.legacyDate (f : PortfolioHolder) : Date :=
  if f==.daf || f.supporting then ⟨2006,8,17⟩ else ⟨1969,5,26⟩

inductive BusinessForm where
  | corporation | partnership | proprietorship | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BusinessContact where
  agent : FoundationPerson
  /-- Attributed shares, excluding interests sheltered by §4943(d)(1). -/
  votes : Nat
  nonvotes : Nat := 0
  donorOrAdvisor : Bool := false
  influentialWithinFiveYears : Bool := false
  relevantFamily4958 : Bool := false
  controlledEntity4958 : Bool := false
  disqualifiedUnder4958c3B : Bool := false
  employeeOwnershipPlan : Bool := false
  deriving Repr, ToJson, FromJson

def BusinessContact.counted (q : BusinessContact) (f : PortfolioHolder) (historic : Bool) :=
  let a := q.agent
  let related := a.commonPFControl || a.samePFContributors
  if historic && q.employeeOwnershipPlan then false
  else if f==.daf then q.donorOrAdvisor || q.relevantFamily4958 || q.controlledEntity4958
  else if f.supporting then q.influentialWithinFiveYears || q.relevantFamily4958 || q.controlledEntity4958 ||
    q.disqualifiedUnder4958c3B || related
  else CharityDuty.barred .excessBusiness (a.basis .excessBusiness)

structure LegacyPortfolio where
  originalPercentBP : Nat
  originalValueBP : Nat
  oldTrustOrWillDistributed : Option Date := none
  judicialSuspensionDays : Nat := 0
  substantialOwnersElectedOutOfFifteen : Bool := false
  lowestCombinedBPAfterDecreases : Nat
  lowestOwnBPAfterDecreases : Nat
  dilutionWithSameSharesBP : Nat := 0
  overTwoDisqualifiedInPhaseTwo : Bool := false
  overTwoDisqualifiedLater : Bool := false
  /-- Additional value-test dispositions in shares of the voting class,
      after the separate value-percentage and reorganization determinations. -/
  requiredDispositionsForValueTest : Nat := 0
  deriving Repr, ToJson, FromJson

def LegacyPortfolio.years (s : LegacyPortfolio) :=
  if s.originalPercentBP>9500 && s.oldTrustOrWillDistributed.isNone then 20
  else if max s.originalPercentBP s.originalValueBP>7500 && !s.substantialOwnersElectedOutOfFifteen then 15 else 10

def LegacyPortfolio.startsSecond (s : LegacyPortfolio) (f : PortfolioHolder) :=
  let start := s.oldTrustOrWillDistributed.getD f.legacyDate
  Statute.plusDays s.judicialSuspensionDays (ISO.afterMonths start (12*s.years))

structure GiftGrace where
  changed : Date
  acquiredWithoutPurchaseOrAuthorizedDPhaseSwitch : Bool
  preexistingExcessUnits : Nat := 0
  previouslyExcessNonvotes : Nat := 0
  unusualSizeOrComplexityDiligenceWithoutReasonableSale : Bool := false
  submittedTimelyToIRSAndState : Bool := false
  feasiblePlanExtensionGranted : Bool := false
  deriving Repr, ToJson, FromJson

def GiftGrace.extended (x : GiftGrace) :=
  x.unusualSizeOrComplexityDiligenceWithoutReasonableSale && x.submittedTimelyToIRSAndState &&
    x.feasiblePlanExtensionGranted

def GiftGrace.ends (x : GiftGrace) := ISO.afterMonths x.changed (if x.extended then 120 else 60)

structure IndependentCompany where
  allVotesAllYear : Bool := false
  noPurchases : Bool := false
  gross : Nat := 0
  connectedChapterOneDeductions : Nat := 0
  chapterOneTax : Nat := 0
  reasonableReserve : Nat := 0
  returnedWithin120Days : Nat := 0
  noInsiderWork : Bool := false
  independentDirectors : Nat := 0
  directors : Nat := 0
  noInsiderLoans : Bool := false
  deriving Repr, ToJson, FromJson

def IndependentCompany.net (c : IndependentCompany) :=
  c.gross-c.connectedChapterOneDeductions-c.chapterOneTax-c.reasonableReserve

def IndependentCompany.free (c : IndependentCompany) :=
  c.allVotesAllYear && c.noPurchases && c.returnedWithin120Days≥c.net &&
    c.noInsiderWork && 2*c.independentDirectors>c.directors && c.noInsiderLoans

structure BusinessInterests where
  holder : PortfolioHolder
  form : BusinessForm
  unrelatedController : Bool := false
  functionallyRelated : Bool := false
  otherGrossIncome : Nat
  passiveIncomeIncludingEligibleGoods : Nat
  atDate : Date
  totalVotes : Nat
  ownedVotes : Nat
  votePrice : Nat
  totalNonvotes : Nat := 0
  ownedNonvotes : Nat := 0
  nonvotePrice : Nat := 0
  /-- One entry per attributed owner. -/
  contacts : List BusinessContact
  authorizedSupportingWaiver : Bool := false
  communityUnderStateDirectionSince20051118 : Bool := false
  legacy : Option LegacyPortfolio := none
  giftGrace : Option GiftGrace := none
  independent : IndependentCompany := {}
  deriving Repr, ToJson, FromJson

structure HoldingLimit where
  otherVotes : Nat
  relatedVotes : Nat
  rightsLimitBP : Nat
  privateLimitBP : Nat
  nonvotingPermitted : Bool
  deMinimis : Bool
  passive : Bool
  transitionalGrace : Bool
  giftGrace : Bool
  allRetainedIndependently : Bool
  excessVotes : Nat
  excessNonvotes : Nat
  excessValue : Nat
  deriving Repr, DecidableEq, ToJson

def BusinessInterests.excluded (x : BusinessInterests) :=
  x.holder==.otherSupporting || x.holder==.trustSplitLimited ||
    (x.holder.supporting && x.authorizedSupportingWaiver) ||
    (x.holder==.supportingNonintegratedIII && x.communityUnderStateDirectionSince20051118)

def estimateHoldings (x : BusinessInterests) : Option HoldingLimit := do
  let old := x.legacy
  let f := x.holder
  let all := x.contacts
  let count := fun parties : List BusinessContact => (parties.map (·.votes)).sum
  let nonvotes := fun parties : List BusinessContact => (parties.map (·.nonvotes)).sum
  guard (x.atDate.valid && x.totalVotes>0 && x.ownedVotes+count all≤x.totalVotes &&
    x.ownedNonvotes+nonvotes all≤x.totalNonvotes &&
    x.independent.independentDirectors≤x.independent.directors &&
    x.giftGrace.all (fun g => g.changed.valid && g.changed.stamp>f.legacyDate.stamp) &&
    old.all (fun g => g.originalPercentBP≤10000 && g.originalValueBP≤10000 &&
      g.oldTrustOrWillDistributed.all (fun d => d.valid && d.stamp≤x.atDate.stamp)))
  let barred := all.filter (fun q => q.counted f old.isSome)
  let related := barred.filter (fun q => q.agent.commonPFControl || q.agent.samePFContributors)
  let other := count barred
  let r := count related
  let entire := x.votePrice*x.totalVotes+x.nonvotePrice*x.totalNonvotes
  let ownValue := x.votePrice*(x.ownedVotes+r)+x.nonvotePrice*(x.ownedNonvotes+nonvotes related)
  let small := x.form != .proprietorship && 50*(x.ownedVotes+r)≤x.totalVotes && 50*ownValue≤entire
  let passive := x.passiveIncomeIncludingEligibleGoods>0 && x.passiveIncomeIncludingEligibleGoods≥19*x.otherGrossIncome
  let independent := f==.privateFund && x.ownedVotes==x.totalVotes && x.independent.free
  let phaseOne := old.any (fun g => x.atDate.stamp<(g.startsSecond f).stamp)
  let grace := x.giftGrace.filter (fun g =>
    g.acquiredWithoutPurchaseOrAuthorizedDPhaseSwitch && g.changed.stamp≤x.atDate.stamp &&
      x.atDate.stamp<g.ends.stamp)
  let comparison : CharityDuty.Ownership :=
    ⟨x.totalVotes,x.ownedVotes,other,r,x.unrelatedController,x.functionallyRelated,0,false,x.votePrice,true⟩
  let normal := 100 * CharityDuty.votingLimit comparison
  let limits := match old with
    | none => (normal,10000)
    | some g =>
      let third := x.atDate.stamp≥(ISO.afterMonths (g.startsSecond f) 180).stamp
      let ceiling := if third && !g.overTwoDisqualifiedInPhaseTwo then 3500 else 5000
      let diluted := if g.dilutionWithSameSharesBP≤200 then g.dilutionWithSameSharesBP else 0
      let combined := min ceiling (min g.originalPercentBP (g.lowestCombinedBPAfterDecreases+diluted))
      let restricted := g.overTwoDisqualifiedInPhaseTwo || (third && g.overTwoDisqualifiedLater)
      let own := min (if restricted then 2500 else ceiling) (max 2000 (g.lowestOwnBPAfterDecreases+diluted))
      (max normal combined,own)
  let allowed := min (limits.1*x.totalVotes/10000-other) (limits.2*x.totalVotes/10000)
  let permitNon := 10000*other≤limits.1*x.totalVotes && x.form != .proprietorship
  let disregard := x.excluded || x.functionallyRelated || independent || passive || small || phaseOne
  let protectedByValue := (old.map (·.requiredDispositionsForValueTest)).getD 0
  let raw := if disregard then 0 else if x.form==.proprietorship then x.ownedVotes
    else min x.ownedVotes (max (x.ownedVotes-allowed) protectedByValue)
  let rawNon := if disregard || permitNon then 0 else x.ownedNonvotes
  let vote := min raw ((grace.map (·.preexistingExcessUnits)).getD raw)
  let non := min rawNon ((grace.map (·.previouslyExcessNonvotes)).getD rawNon)
  return ⟨other,r,limits.1,limits.2,permitNon,small,passive,phaseOne,grace.isSome,independent,vote,non,
    x.votePrice*vote+x.nonvotePrice*non⟩

end TaxLaw.BusinessCreditsLaw
