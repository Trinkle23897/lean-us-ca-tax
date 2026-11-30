import TaxLaw.FoundationHoldingLimits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

structure BusinessYear where
  peak : BusinessInterests
  closing : Option BusinessInterests := none
  peakAndClosingDateAttributionsEstablished : Bool
  clock : EventClock
  inspectParty : Nat := 0
  earlierYearInitialTaxImposed : Bool := false
  fullyDivestedExcessOnCureDate : Bool := false
  deriving Repr, ToJson, FromJson

structure BusinessHoldingTax where
  peak : HoldingLimit
  yearEndsDuringPeriod : Bool
  closing : Option HoldingLimit
  assessed : CharityDuty.Charges
  deriving Repr, DecidableEq, ToJson

def businessExcessTax (x : BusinessYear) : Option BusinessHoldingTax := do
  let c := x.clock
  guard (x.peakAndClosingDateAttributionsEstablished && x.peak.atDate.year==2025 &&
    x.peak.atDate.stamp≤c.asOf.stamp && x.closing.isSome==c.firstClose.isSome &&
    x.closing.all (fun q => some q.atDate==c.firstClose))
  let a ← estimateHoldings x.peak
  let close ← x.closing.mapM estimateHoldings
  let inYear := c.occurred.stamp≤20251231 && 20251231≤(c.taxableThrough false).stamp
  let initial := if inYear then a.excessValue else 0
  let later := if initial>0 || x.earlierYearInitialTaxImposed then ((close.map (·.excessValue)).getD 0) else 0
  let facts ← c.facts .excessBusiness 0 later x.fullyDivestedExcessOnCureDate
  let assessed ← (CharityDuty.collect {facts with
    initialAmountEachRequiredPeriod := [initial],remainedUncorrectedAtTaxablePeriodEnd := later>0}).toOption
  return ⟨a,inYear,close,assessed⟩

def stakeExample (votes : Nat) : BusinessInterests := {
  holder := .privateFund,form := .corporation,otherGrossIncome := 40000,passiveIncomeIncludingEligibleGoods := 0,
  atDate := ⟨2025,12,15⟩,totalVotes := 10000,ownedVotes := votes,votePrice := 100,
  contacts := [{agent := ownerPerson 2001,votes := 2200}]}

def excessiveHolding : BusinessYear :=
  ⟨stakeExample 201,some {(stakeExample 201) with atDate := ⟨2026,3,1⟩},true,foundationClock,0,false,true⟩

def bothClasses : BusinessInterests :=
  {(stakeExample 200) with totalNonvotes := 1000,ownedNonvotes := 21,nonvotePrice := 100}

theorem separate_value_condition_for_two_percent :
    (estimateHoldings (stakeExample 200)).map (·.excessValue) = some 0 ∧
    (estimateHoldings bothClasses).map (·.excessValue) = some 22100 := by decide +kernel

theorem first_year_holding_survives_later_correction :
    (businessExcessTax excessiveHolding).map (fun t =>
      (t.assessed.secondCents,t.assessed.principalRemainingCents)) = some (4020000,201000) := by decide +kernel

def legacyLimitsRows (x : BusinessInterests) (r : Option HoldingLimit) : TradeRows :=
  let held := x.legacy
  let ok := held.isSome && r.isSome
  let limit := ratioIf ok ((r.map (·.rightsLimitBP)).getD 0 : Nat) 10000
  let remain := ratioIf ok ((r.map (·.privateLimitBP)).getD 0 : Nat) 10000
  let phase := held.map (fun l => l.startsSecond x.holder)
  let span := fun n => countIf (held.any (fun l => l.years==n)) n
  let diluted := held.map (·.dilutionWithSameSharesBP)
  let votes := countIf ok x.ownedVotes
  let grace := x.giftGrace
  let untilDate := eventDateRow (grace.map (·.ends))
  let preexisting := (grace.map (·.preexistingExcessUnits)).getD 0
  let added := grace.any (·.extended)
  let solvent := traceIf added "Extended disposition period"
  let difficult := traceIf (grace.any (·.unusualSizeOrComplexityDiligenceWithoutReasonableSale)) "Diligent disposition efforts"
  let plan := traceIf (grace.any (·.submittedTimelyToIRSAndState)) "Federal and state plan submissions"
  [[limit],[limit,remain],[ratioIf (diluted.any (fun n => n≤200)) (diluted.getD 0 : Nat) 10000],[votes],
   [countIf ok ((held.map (·.requiredDispositionsForValueTest)).getD 0)],
   [checkIf ok "Apply reorganization regulations"],[eventDateRow phase],[span 20],[span 15],[span 10],
   [countIf ok ((held.map (·.judicialSuspensionDays)).getD 0)],[remain],[limit,remain],
   [eventDateRow (phase.map (fun d => ISO.afterMonths d 180))],
   [traceIf (held.any (·.substantialOwnersElectedOutOfFifteen)) "Contributor election"],
   [eventDateRow (held.bind (·.oldTrustOrWillDistributed))],
   [eventDateRow (grace.map (·.changed))],[untilDate],[countIf (r.any (·.giftGrace)) preexisting],
   [checkIf grace.isSome "Disqualified-party purchase producing phase limit"],[solvent],[solvent],
   [difficult],[difficult],[plan],[plan],[plan],[untilDate,solvent]]

def coveredOwnerRows (f : PortfolioHolder) (q : BusinessContact) (community exempt : Bool) : TradeRows :=
  let d := f==.daf
  let s := f.supporting
  let phasing := fun b => dateIf b f.legacyDate
  let votes := fun b => countIf b q.votes
  let affiliated := q.agent.commonPFControl || q.agent.samePFContributors
  let owner := q.agent.ownerOfSubstantialInterestBP
  let stake := fun k => ratioIf (s && owner>2000 && q.agent.kindOfInterest==k) owner 10000
  let iii := traceIf (f==.supportingNonintegratedIII) "Nonintegrated type III"
  let supporting := traceIf s "Treat as private foundation"
  [[traceIf d "DAF treated as foundation"],[votes (d && q.counted f false)],
   [votes (d && q.donorOrAdvisor)],[votes (d && q.relevantFamily4958)],[votes (d && q.controlledEntity4958)],
   [phasing d],[phasing d],[dateIf d ⟨2007,1,1⟩],
   [supporting],[traceIf (s && exempt) "Secretary exemption"],[supporting],[iii],
   [traceIf (f==.typeIIRestrictedGift) "Supervised in connection and accepted restricted contribution"],
   [votes (s && q.counted f false)],[votes (s && q.influentialWithinFiveYears)],
   [votes (s && q.relevantFamily4958)],[votes (s && q.controlledEntity4958)],
   [votes (s && q.disqualifiedUnder4958c3B)],[votes (s && affiliated)],
   [votes (s && q.agent.commonPFControl)],[votes (s && q.agent.samePFContributors)],
   [votes (s && affiliated)],[votes (s && q.agent.substantialUnder507)],
   [votes (s && q.agent.managerByPosition)],[stake q.agent.kindOfInterest],[stake .votes],[stake .profits],
   [stake .beneficial],[stake q.agent.kindOfInterest],[supporting],[iii],
   [checkIf (f==.otherSupporting) "Determine functional integration"],
   [traceIf (f==.supportingNonintegratedIII && community) "Community holding excluded"],
   [phasing s],[phasing s],[dateIf s ⟨2007,1,1⟩]]

end TaxLaw.BusinessCreditsLaw
