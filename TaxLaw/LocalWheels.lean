import TaxLaw.TransitBonds
namespace TaxLaw.LocalLevies
open SourceReading Procedure Merchants Lean
def continuation (already yes votes : Nat) := already<2 || FuelSale.strictMajority yes votes
def timely (signed : Date) (year : Nat) :=
 signed.valid && year≥1968 && signed.stamp ≤ (year-1)*10000+901
def transitValid (congestionReducible costExceedsRevenue lessNeedForFareRise : Bool)
 (votesYes votes : Nat) :=
 congestionReducible && costExceedsRevenue && lessNeedForFareRise && FuelSale.atLeastTwoThirds votesYes votes
def afterFareRise (active : Bool) (changed : Option Date) (day : Date) :=
 active && changed.any (fun (d : Date) => d.valid && d.stamp≤day.stamp)
def localAssessmentBP (partFiveNetBP : Nat) :=
 if partFiveNetBP>200 then none else some (200-partFiveNetBP)
def begin (election : Date) : Date := ⟨election.year+1,if election.month≤6 then 1 else 7,1⟩
def afterFiscalEnd (change : Date) : Date :=
 ⟨change.year+(if change.month≥7 then 1 else 0),7,1⟩
theorem general_revenue_rate (rate localBP : Nat) (h : localAssessmentBP rate = some localBP) :
 rate+localBP=200 ∧ localBP≤200 := by unfold localAssessmentBP at h;grind
theorem third_needs_voters (n yes votes : Nat) (h : n≥2) :
 continuation n yes votes = true ↔ FuelSale.strictMajority yes votes := by simp [continuation];omega
def revenueCorrection (estimate revision : Nat) :=
 (estimate-revision,revision-estimate)
theorem no_two_refunds (a b : Nat) :
 (revenueCorrection a b).1=0 ∨ (revenueCorrection a b).2=0 := by dsimp [revenueCorrection];omega
def county_11101 : Article "CA:11101" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (expresswayPlan,financedFirstStage,countyHighwayBonds) := q
    expresswayPlan && financedFirstStage && countyHighwayBonds≥70000000)⟩
def department_11102 : Article "CA:11102" :=
  ⟨CivicProperty.institution "DMV"⟩
def power_11103 : Article "CA:11103" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (ordinance,priorCollections,votesYesOnQuestion,votes) := q
    ordinance && continuation priorCollections votesYesOnQuestion votes)⟩
def operative_11104 : Article "CA:11104" :=
  ⟨onFacts (fun q : Nat × Date × Date =>
    let (year,adopted,delivered) := q
    timely adopted year && timely delivered year)⟩
def repeal_11105 : Article "CA:11105" :=
  ⟨onFacts (fun q : Nat × Date =>
    let (year,action) := q
    timely action year)⟩
def annualCeiling_11106 : Article "CA:11106" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat =>
    let (operatesLocally,registrable,exempt,incorporatesPart5AndChanges,contractedStartJanRoadUse,classAnnualCents) := q
    if operatesLocally && registrable && !exempt && incorporatesPart5AndChanges && contractedStartJanRoadUse && classAnnualCents≤1000 then some classAnnualCents else none)⟩
def transfer_11107 : Article "CA:11107" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (fees,refunds,additionalDMVCost) := q
    fees-refunds-additionalDMVCost)⟩
def residence_11108 : Article "CA:11108" :=
  ⟨onFacts (fun q : String × Option String =>
    let (recorded,proven) := q
    proven.getD recorded)⟩
def actors_11151 : Article "CA:11151" :=
  ⟨CivicProperty.institution "DMV and the City and County of San Francisco."⟩
def adopt_11152 : Article "CA:11152" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (traffic,expense,fare,yes,votes) := q
    transitValid traffic expense fare yes votes)⟩
def stop_11152_5 : Article "CA:11152.5" :=
  ⟨onFacts (fun q : Bool × Option Date × Date =>
    let (active,increaseDuringOperation,asOf) := q
    (afterFareRise active increaseDuringOperation asOf,increaseDuringOperation.map (fun (d : Date) => (⟨d.year+1,1,1⟩ : Date))))⟩
def period_11153 : Article "CA:11153" :=
  ⟨onFacts (fun q : Date × Date =>
    let (adopted,originalDateOrRenewalExpiry) := q
    originalDateOrRenewalExpiry.year>adopted.year)⟩
def surcharge_11154 : Article "CA:11154" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Bool × Nat × Nat =>
    let (active,coveredRegistration,commercial,pounds,timelyContractTransitUse,rateBP,vlfCents) := q
    if active && coveredRegistration && !(commercial && pounds>4000) && timelyContractTransitUse && rateBP≤1500 then some (rateBP*vlfCents,10000) else none)⟩
def payCounty_11155 : Article "CA:11155" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (netAfterRefund,dmvAdmin) := q
    netAfterRefund-dmvAdmin)⟩
def countySitus_11156 : Article "CA:11156" :=
  ⟨onFacts (fun q : Bool × String × String =>
    let (naturalPerson,residence,principalGarage) := q
    if naturalPerson then residence else principalGarage)⟩
def situs_11160 : Article "CA:11160" :=
  ⟨onFacts (fun inCityAndCountySF : Bool => inCityAndCountySF)⟩
def residence_11161 : Article "CA:11161" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (addressInSF,provedElsewhere) := q
    addressInSF && !provedElsewhere)⟩
def adoption_11162 : Article "CA:11162" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat × Bool × Bool =>
    let (compliant,supervisorsYes,supervisorsAll,popularYes,popularVotes,immediatelyCertifiedDMVAndFTB,noClasses) := q
    compliant && FuelSale.atLeastTwoThirds supervisorsYes supervisorsAll && FuelSale.strictMajority popularYes popularVotes && immediatelyCertifiedDMVAndFTB && noClasses)⟩
def rate_11163 : Article "CA:11163" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date × Nat × Date =>
    let (residentSubject,approved,election,day,rateAfterAnyRequiredDelay,rateChanged) := q
    let first := begin election
    (first,afterFiscalEnd rateChanged,if residentSubject && approved && day.stamp≥first.stamp then localAssessmentBP rateAfterAnyRequiredDelay else none))⟩
def earlierElection_11163_2 : Article "CA:11163.2" :=
  ⟨onFacts (fun q : Bool × Date × Date × Date =>
    let (validApprovalBeforeAct,effective,ratified,levy) := q
    validApprovalBeforeAct && effective.stamp<ratified.stamp && ratified.stamp<levy.stamp && (California.Statute.plusDays 90 effective).stamp≤levy.stamp)⟩
def net_11164 : Article "CA:11164" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (collections,outstandingAdmin,revisedStateRevenueLoss) := q
    collections-outstandingAdmin-revisedStateRevenueLoss)⟩
def supplement_11165 : Article "CA:11165" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (stateApportionment,_reducedLocalRevenue) := q
    (stateApportionment,0))⟩
def estimates_11166 : Article "CA:11166" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (year,incomeLoss,corporateLoss,actualReturnsRevision) := q
    ((year+1,incomeLoss+corporateLoss),(year+2,actualReturnsRevision)))⟩
def settlement_11167 : Article "CA:11167" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (postRepealReport,estimate,revision) := q
    if postRepealReport then some (revenueCorrection estimate revision) else none)⟩
end TaxLaw.LocalLevies
