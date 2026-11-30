import TaxLaw.MarketEntries
import TaxLaw.UnitaryUtilityAllocation

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure RailCounty where
  priorAllocated : Nat := 0
  oldTrackUnits : Nat := 0
  newTrackUnits : Nat := 0
  deriving Repr, ToJson, FromJson

structure RailAssessment where
  regulatedRailBOEAssessment : Bool := false
  eligibleBuildingOrTransferFacility : Bool := false
  districtRedevelopment : Bool := false
  year : Nat := 0
  unitaryValue : Nat := 0
  qualifyingCost : Nat := 0
  selected : Nat := 0
  land2006 : Nat := 0
  structures2006 : Nat := 0
  personal2006 : Nat := 0
  schoolRevenuePrior : Nat := 0
  jurisdictionPrior : Nat := 0
  priorAll : Nat := 0
  local93RatePPM : Nat := 0
  completedAndInService : California.Date := ⟨2025,1,1⟩
  countyShares : List RailCounty := []
  deriving Repr, ToJson, FromJson


def adjustMileage (z : RailCounty) : Option CountyRatio :=
  if z.oldTrackUnits == 0 then none else some (countyFraction (z.priorAllocated*z.newTrackUnits) z.oldTrackUnits)

structure RailDistribution where
  siteOnly : CountyRatio
  adjustedPriorCounty : CountyRatio
  proRataIncrease : Bool
  countyValue : CountyRatio
  landBuildingPersonal : List CountyRatio
  localAllocation : CountyRatio
  schoolLocal : CountyRatio
  schoolCountywide : Option CountyRatio
  redevelopmentBar : Bool
  deriving Repr, ToJson, DecidableEq

def railAllocation (z : RailAssessment) (rates : Option CountyRateData) : Option RailDistribution := do
  guard (z.year ≥ 2007 && z.regulatedRailBOEAssessment && z.completedAndInService.valid &&
    z.priorAll > 0 && z.schoolRevenuePrior ≤ z.priorAll && z.jurisdictionPrior ≤ z.priorAll)
  let eligible := z.eligibleBuildingOrTransferFacility && z.qualifyingCost ≥ 100000000 &&
    z.completedAndInService.stamp > 20070101 && z.completedAndInService.stamp < (z.year+1)*10000+701
  let site := if eligible then z.qualifyingCost else 0
  let classes := [z.land2006,z.structures2006,z.personal2006]
  guard (site ≤ 5*z.unitaryValue && classes.sum > 0)
  let pool := 5*z.unitaryValue-site
  let shares ← z.countyShares.mapM adjustMileage
  let share ← shares[z.selected]?
  let prior := shares.foldl addCountyShares (0,1)
  guard (prior.1 > 0)
  let alloc := countyFraction (pool*share.1*prior.2) (5*share.2*prior.1)
  let byType := classes.map fun v => countyFraction (alloc.1*v) (alloc.2*classes.sum)
  let siteTax := fun amount => countyFraction (site*z.local93RatePPM*amount) (5000000*z.priorAll)
  let school := (rates.bind (countyUnitaryRates z.year)).map fun r =>
    countyFraction (alloc.1*r.total.1*z.schoolRevenuePrior) (alloc.2*r.total.2*z.priorAll)
  return ⟨countyFraction site 5,share,pool*prior.2 > 5*prior.1,alloc,byType,siteTax z.jurisdictionPrior,
    siteTax z.schoolRevenuePrior,school,z.year == 2007 && z.districtRedevelopment⟩

structure SacramentoHistory where
  coveredDistrictAndRevenueSource : Bool := false
  fiscal : Nat := 0
  orderAllocation : Nat := 0
  priorTotalUnderCAndE : Nat := 0
  otherwise1991 : Nat := 0
  reduction1990 : Nat := 0
  approved1990 : Nat := 0
  districtRevenue1990 : Nat := 0
  areaShare1990 : Nat := 0
  areaShareWithoutAdjustment : Nat := 0
  deriving Repr, ToJson, FromJson

def riverDistrict (s : SacramentoHistory) : Option (Nat × Option CountyRatio) := do
  guard (s.coveredDistrictAndRevenueSource && s.fiscal ≥ 1989 && s.fiscal != 1993)
  if s.fiscal < 1991 then return (s.orderAllocation,none)
  guard (s.otherwise1991+s.approved1990 ≥ s.reduction1990)
  let adjusted := s.otherwise1991+s.approved1990-s.reduction1990
  let increment := if s.districtRevenue1990 == 0 then none else
    some (countyFraction (s.districtRevenue1990*s.areaShareWithoutAdjustment+adjusted*s.areaShare1990) s.districtRevenue1990)
  return (if s.fiscal == 1991 then adjusted else s.priorTotalUnderCAndE,increment)

structure ProjectValley where
  georgeBaseSanBernardino : Bool := false
  fiscal : Nat := 0
  counterfactual1997 : Nat := 0
  otherRevenues : Nat := 0
  jurisdictionInOther : Nat := 0
  aidIncrease : Nat := 0
  financeInterestThroughPayment : Nat := 0
  pooledRatePPM : Nat := 0
  bondRatePPM : Option Nat := none
  deriving Repr, ToJson, FromJson


def victorDeadline (p : ProjectValley) : Option California.Date :=
  let y := p.fiscal+1
  if p.georgeBaseSanBernardino && y ≥ 2004 && (y-2004)%5 == 0 then some ⟨y,6,30⟩ else none
structure CountyOneALoan where
  fiscal : Nat := 0
  priorExcludingAdded : Nat := 0
  added9768 : Nat := 0
  added9770 : Nat := 0
  countyReduction : Nat := 0
  countyReliefOther : Nat := 0
  unsoldOffer : Nat := 0
  reliefApproved : Nat := 0
  contributionForOthers : Nat := 0
  agreedIncrease : Nat := 0
  agreedDecrease : Nat := 0
  redevelopmentPaid : Nat := 0
  unnecessaryTransfer : Nat := 0
  retainedBalance : Nat := 0
  subjectLocalAgency : Bool := false
  bankruptcyRisk : Bool := false
  reservesExtreme : Bool := false
  approvedHardship : Bool := false
  certifiedDec10 : Bool := false
  agreementTwoCountyAgencies : Bool := false
  laterReceivableException : Bool := false
  redevelopmentTimelyNotice : Bool := false
  receivedBeforeTransfer : Bool := false
  allowedInCountyService : Bool := false
  trialCourt : Bool := false
  bondsIssued : Option California.Date := none
  requestReceived : Option California.Date := none
  agreementNotice : Option California.Date := none
  transferDirected : Option California.Date := none
  deriving Repr, ToJson, FromJson

def hardshipDeadlineCA (q : CountyOneALoan) : California.Date :=
  let d := (q.bondsIssued.map (California.Statute.plusDays 30)).getD ⟨2009,12,1⟩
  if d.stamp < 20091201 then d else ⟨2009,12,1⟩

def hardshipAuthorizedCA (q : CountyOneALoan) :=
  q.certifiedDec10 && q.approvedHardship && q.bondsIssued.all California.Date.valid &&
  q.requestReceived.any (fun d => d.valid && d.stamp ≤ (hardshipDeadlineCA q).stamp) &&
  q.reliefApproved ≤ q.unsoldOffer && 10*(q.reliefApproved+q.countyReliefOther) ≤ q.countyReduction

def countyAgreement (q : CountyOneALoan) :=
  q.agreementTwoCountyAgencies && q.agreementNotice.any (fun d => d.valid &&
    (d.stamp ≤ 20091102 || q.laterReceivableException))

structure CountyLoanResult where
  gross : CountyRatio
  relief : Nat
  agencyReduction : CountyRatio
  aggregateInstallment : CountyRatio
  redevelopmentReplaces : Nat
  transferBy : Option California.Date
  deriving Repr, DecidableEq, ToJson

def loanCA2009 (q : CountyOneALoan) : Option CountyLoanResult := do
  guard (q.fiscal == 2009 && q.subjectLocalAgency &&
    (q.reliefApproved == 0 || hardshipAuthorizedCA q) &&
    (q.agreedIncrease+q.agreedDecrease == 0 || countyAgreement q))
  let gross := 8*(q.priorExcludingAdded+q.added9768+q.added9770)
  let replacement := if q.redevelopmentTimelyNotice && q.receivedBeforeTransfer then q.redevelopmentPaid else 0
  let added := gross+100*(q.contributionForOthers+q.agreedIncrease)
  let deductions := 100*(q.reliefApproved+q.agreedDecrease+replacement)
  guard (100*q.reliefApproved ≤ gross && gross ≤ 100*q.countyReduction && deductions ≤ added &&
    added-deductions ≤ 100*q.countyReduction && 10*(q.reliefApproved+q.countyReliefOther) ≤ q.countyReduction)
  let deadline := (q.transferDirected.filter fun d => d.valid && q.allowedInCountyService).map (California.Statute.plusDays 5)
  return ⟨countyFraction gross 100,q.reliefApproved,countyFraction (added-deductions) 100,
    countyFraction q.countyReduction 2,replacement,deadline⟩

structure OneARepayment where
  coveredDebt : Bool := false
  periodicDue : Bool := false
  bonded : Bool := false
  timelyFiniteRate : Bool := false
  certifiedDate : Bool := false
  statutoryMandamusParty : Bool := false
  unpaidJune30 : Bool := false
  unpaidPrincipal : Nat := 0
  periodicInterest : Nat := 0
  accruedInterest : Nat := 0
  ratePPM : Nat := 0
  pooledPPM : Nat := 0
  independentDefeasanceCost : Option Nat := none
  noticeToCommittee : Option California.Date := none
  order : Option California.Date := none
  repaymentDay : California.Date := ⟨2025,1,1⟩
  deriving Repr, ToJson, FromJson

def authorizedEarlyOneA (q : OneARepayment) :=
  q.repaymentDay.stamp < 20130606 && q.order.any (fun d => d.valid && d.stamp ≤ q.repaymentDay.stamp &&
    q.noticeToCommittee.any (fun n => n.valid && (California.Statute.plusDays 30 n).stamp ≤ d.stamp))

def amountUnderOneA (q : OneARepayment) : Option Nat := do
  guard (q.coveredDebt && q.repaymentDay.valid)
  if q.bonded then
    if authorizedEarlyOneA q then q.independentDefeasanceCost
    else some (q.unpaidPrincipal+q.periodicInterest+q.accruedInterest)
  else do
    guard (q.timelyFiniteRate && q.ratePPM > q.pooledPPM && q.ratePPM ≤ 60000)
    return q.unpaidPrincipal+q.accruedInterest

structure HistoricalAndRailAllocation where
  rail : Option RailAssessment := none
  rates : Option CountyRateData := none
  river : Option SacramentoHistory := none
  project : Option ProjectValley := none
  loan : Option CountyOneALoan := none
  repayment : Option OneARepayment := none
  deriving Repr, FromJson, ToJson

structure SpecialCountyProceeds where
  rail : Option RailDistribution
  riverBase : Option Nat
  riverIncrement : Option CountyRatio
  projectPayment : Option Nat
  otherJurisdictionCut : Option CountyRatio
  projectRemitBy : Option California.Date
  aidPlusInterest : Option Nat
  interestPPM : Option Nat
  reduction : Option CountyLoanResult
  hardshipBy : Option California.Date
  repaidOnSchedule : Option Bool
  dueToIssuerOrAgency : Option Nat
  canSeekMandamus : Bool
  deriving Repr, DecidableEq, ToJson

def districtAdjustments (x : HistoricalAndRailAllocation) : SpecialCountyProceeds :=
  let r := x.rail.bind fun z => railAllocation z x.rates
  let s := x.river.bind riverDistrict
  let v := x.project.filter fun z => z.fiscal ≥ 1999 && z.georgeBaseSanBernardino
  let deadline := v.bind victorDeadline
  let loan := x.loan.bind loanCA2009
  let debt := x.repayment.filter (·.coveredDebt)
  { rail := r
    riverBase := s.map Prod.fst
    riverIncrement := s.bind Prod.snd
    projectPayment := v.map (·.counterfactual1997)
    otherJurisdictionCut := (v.filter fun a => a.otherRevenues > 0 && a.jurisdictionInOther ≤ a.otherRevenues && a.counterfactual1997 ≤ a.otherRevenues).map fun a => countyFraction (a.jurisdictionInOther*a.counterfactual1997) a.otherRevenues
    projectRemitBy := deadline
    aidPlusInterest := (v.filter fun _ => deadline.isSome).map fun a => a.aidIncrease+a.financeInterestThroughPayment
    interestPPM := v.map fun a => a.bondRatePPM.getD a.pooledRatePPM
    reduction := loan
    hardshipBy := (x.loan.filter fun a => a.fiscal == 2009 && a.bondsIssued.all California.Date.valid).map hardshipDeadlineCA
    repaidOnSchedule := debt.map fun z => z.repaymentDay.valid && ((z.repaymentDay.stamp ≥ 20130606 && z.repaymentDay.stamp ≤ 20130613) || authorizedEarlyOneA z)
    dueToIssuerOrAgency := debt.bind amountUnderOneA
    canSeekMandamus := debt.any fun z => z.statutoryMandamusParty && z.unpaidJune30 }

def applyDistrictAdjustments (x : HistoricalAndRailAllocation) := some (districtAdjustments x)
def railTerminal (cost : Nat) : HistoricalAndRailAllocation :=
  {rail := some {
     regulatedRailBOEAssessment := true, eligibleBuildingOrTransferFacility := true,
     qualifyingCost := cost, year := 2025, unitaryValue := 820000000,
     schoolRevenuePrior := 50, jurisdictionPrior := 5, priorAll := 100, local93RatePPM := 10000,
     countyShares := [⟨300000000,600,800⟩,⟨200000000,400,400⟩],
     land2006 := 1, structures2006 := 2, personal2006 := 2},
   rates := (electricSubdivision false).rates}

def countyBorrowing (relief : Nat) : HistoricalAndRailAllocation :=
  {loan := some {
     fiscal := 2009, subjectLocalAgency := true, priorExcludingAdded := 900000, added9770 := 100000,
     countyReduction := 400000, unsoldOffer := 80000, reliefApproved := relief, approvedHardship := true,
     certifiedDec10 := true, requestReceived := some ⟨2009,11,30⟩},
   repayment := some {
     coveredDebt := true, timelyFiniteRate := true, ratePPM := 35000, pooledPPM := 25000,
     unpaidPrincipal := 40000, accruedInterest := 4400, repaymentDay := ⟨2013,6,13⟩}}

def victorValley (year : Nat) : HistoricalAndRailAllocation :=
  {project := some ⟨true,year,300000,5000000,900000,44000,5800,23000,none⟩}

theorem rail_cost_threshold_and_mileage :
    (districtAdjustments (railTerminal 99999999)).rail.map (·.siteOnly) = some (0,1) ∧
    (districtAdjustments (railTerminal 100000000)).rail.map (·.countyValue) = some (1600000000,3) ∧
    (districtAdjustments (railTerminal 100000000)).rail.map (·.schoolLocal) = some (100000,1) := by decide +kernel

theorem hardship_county_limit_and_repayment :
    (districtAdjustments (countyBorrowing 40000)).reduction.map (·.agencyReduction) = some (40000,1) ∧
    (districtAdjustments (countyBorrowing 40001)).reduction = none ∧
    (districtAdjustments (countyBorrowing 40000)).dueToIssuerOrAgency = some 44400 := by decide +kernel

theorem fifth_year_remittance :
    (districtAdjustments (victorValley 2023)).aidPlusInterest = some 49800 ∧
    (districtAdjustments (victorValley 2024)).aidPlusInterest = none := by decide +kernel
def localShare100_06Rows (x : HistoricalAndRailAllocation) : TradeRows :=
  let v := districtAdjustments x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))
  let installment := alloc (v.reduction.map (·.aggregateInstallment))
  let posted := v.reduction.isSome
  let debt := x.repayment.filter (·.coveredDebt)
  let bonds := debt.filter (·.bonded)
  let localDebt := debt.filter (!·.bonded)
  let report := dateIf posted ⟨2010,1,15⟩
  let finalReport := dateIf posted ⟨2010,5,15⟩

  List.flatten
    [[[ok posted],
      [alloc (v.reduction.map (·.gross))],
      [cashProjection x.loan (fun z => z.added9768+z.added9770), traceIf posted "Protect §97.68 apportionment from reduction"],
      [installment, dateIf posted ⟨2010,1,15⟩, dateIf posted ⟨2010,5,3⟩],
      [day v.hardshipBy],
      [ok (x.loan.any (fun z => z.bankruptcyRisk))],
      [ok (x.loan.any (fun z => z.reservesExtreme))],
      [cashProjection v.reduction (·.relief), alloc (v.reduction.map (·.agencyReduction))],
      [ok (x.loan.any (fun z => 10*(z.reliefApproved+z.countyReliefOther) ≤ z.countyReduction))],
      [ok (x.loan.any (fun z => countyAgreement z))],
      [cashProjection v.reduction (fun z => z.redevelopmentReplaces)],
      [ok (x.loan.any (fun z => posted && z.allowedInCountyService))],
      [traceIf posted "Keep county expenditure records and report to Department of Finance"],
      [traceIf (posted && x.loan.any (·.trialCourt)) "Reimburse General Fund transfer to Trial Court Trust Fund"],
      [day (v.reduction.bind (·.transferBy))],
      [cashProjection x.loan (fun z => z.retainedBalance)],
      [cashProjection x.loan (·.unnecessaryTransfer), dateIf posted ⟨2010,6,1⟩, traceIf posted "Transfer excess to ERAF, excluding community colleges and excess-local allocations"],
      [report, finalReport, traceIf posted "Copy each agency"],
      [report, finalReport, traceIf posted "Report each calculation to Finance, Legislative Analyst and local agencies"],
      [ok (x.loan.any (fun z => z.fiscal ≥ 2010))],
      [dateIf debt.isSome ⟨2013,6,13⟩, ok (v.repaidOnSchedule == some true)],
      [cashProjection (v.dueToIssuerOrAgency.filter fun _ => bonds.isSome) Int.ofNat],
      [cashProjection bonds (·.unpaidPrincipal)],
      [cashProjection bonds (·.periodicInterest), traceIf (bonds.any (·.periodicDue)) "Pay no later than periodic payment dates"],
      [cashProjection bonds (·.accruedInterest)],
      [ok (bonds.any (·.certifiedDate))],
      [cashProjection ((bonds.filter authorizedEarlyOneA).bind (·.independentDefeasanceCost)) Int.ofNat],
      [cashProjection (v.dueToIssuerOrAgency.filter fun _ => localDebt.isSome) Int.ofNat],
      [cashProjection localDebt (·.unpaidPrincipal)],
      [fractionProjection localDebt (fun z => (z.ratePPM,1000000)), cashProjection localDebt (·.accruedInterest)],
      [ok (debt.any authorizedEarlyOneA)],
      [traceIf debt.isSome "Subject to schools and GO bond debt service priority"],
      [traceIf debt.isSome "Continuous appropriation"],
      [ok v.canSeekMandamus],
      [traceIf v.canSeekMandamus "Priority, including original petition to California Supreme Court"]],
     List.replicate 3 [traceIf debt.isSome "Legislature finds full and timely principal and interest repayment required"]]

def localShare100_11Rows (x : HistoricalAndRailAllocation) : TradeRows :=
  let v := districtAdjustments x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))
  let rail := v.rail

  [[ok v.rail.isSome],
   [ok (v.rail.any (fun z => z.siteOnly.1 > 0))],
   [alloc (rail.map (·.siteOnly))],
   [alloc (rail.map (·.localAllocation)), alloc (rail.map (·.schoolLocal))],
   [alloc (rail.map (·.countyValue))],
   [alloc (rail.map (·.countyValue))],
   [alloc (rail.map (·.adjustedPriorCounty))],
   [ok (v.rail.any (fun z => z.proRataIncrease))],
   [alloc (rail.bind fun z => z.landBuildingPersonal[0]?), alloc (rail.bind fun z => z.landBuildingPersonal[1]?), alloc (rail.bind fun z => z.landBuildingPersonal[2]?)],
   [alloc ((x.rail.bind fun z => x.rates.bind (countyUnitaryRates z.year)).map (·.total))],
   [traceIf rail.isSome "Apply §100 allocations subject to school and redevelopment exceptions"],
   [alloc (rail.bind (·.schoolCountywide))],
   [ok (v.rail.any (fun z => z.redevelopmentBar))],
   [ok x.rail.isSome],
   [ok (x.rail.any (fun z => z.eligibleBuildingOrTransferFacility))],
   [ok (x.rail.any (fun z => z.qualifyingCost ≥ 100000000))],
   [ok (x.rail.any (fun z => z.completedAndInService.stamp > 20070101))],
   [alloc (rail.map (·.adjustedPriorCounty))],
   [num ((x.rail.bind fun z => z.countyShares[z.selected]?).map (·.newTrackUnits))]]

def localShare100_6Rows (x : HistoricalAndRailAllocation) : TradeRows :=
  let v := districtAdjustments x
  let ok (b : Bool) := traceIf b "Applicable"
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))
  let active := v.riverBase.isSome

  [[ok active],
   [ok (x.river.any (fun z => z.coveredDistrictAndRevenueSource))],
   [cashProjection (v.riverBase.filter fun _ => x.river.any (·.fiscal == 1991)) Int.ofNat],
   [cashProjection x.river (fun z => z.reduction1990)],
   [cashProjection x.river (fun z => z.approved1990)],
   [cashProjection (v.riverBase.filter fun _ => x.river.any (·.fiscal ≥ 1992)) Int.ofNat],
   [alloc v.riverIncrement],
   [cashProjection x.river (fun z => z.areaShareWithoutAdjustment)],
   [fractionProjection (x.river.filter fun _ => v.riverIncrement.isSome) (fun z => ((z.otherwise1991+z.approved1990-z.reduction1990)*z.areaShare1990,z.districtRevenue1990))],
   [ok (x.river.any (fun z => z.fiscal == 1993))]]

def localShare100_7Rows (x : HistoricalAndRailAllocation) : TradeRows :=
  let v := districtAdjustments x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))

  [[ok v.projectPayment.isSome],
   [cashProjection v.projectPayment (fun z => z)],
   [alloc v.otherJurisdictionCut],
   [day v.projectRemitBy, cashProjection v.aidPlusInterest Int.ofNat]]

def areaDistributionCalcRule (k : String) (x : HistoricalAndRailAllocation) : Option (Resolution SpecialCountyProceeds) := do
  guard (["CA:100.06@RTC100.06.20096348","CA:100.11@RTC100.11.20067913","CA:100.6@RTC100.6.1994116716","CA:100.7@RTC100.7.19996112"].contains k)
  let r ← applyDistrictAdjustments x
  return .onlyWhen true r r

theorem areaDistributionCalc_exact (k : String) (x : HistoricalAndRailAllocation) (r : SpecialCountyProceeds) :
    resolve (areaDistributionCalcRule k) x = some r ↔ permits (areaDistributionCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AreaDistributionQuestion where
  | localShare100_06 (facts : HistoricalAndRailAllocation)
  | localShare100_11 (facts : HistoricalAndRailAllocation)
  | localShare100_6 (facts : HistoricalAndRailAllocation)
  | localShare100_7 (facts : HistoricalAndRailAllocation)
  deriving Repr, ToJson, FromJson

def areaDistributionPlan : AreaDistributionQuestion → Plan TradeEffect
  | .localShare100_06 x => ⟨"CA:100.06@RTC100.06.20096348",localShare100_06Rows x⟩
  | .localShare100_11 x => ⟨"CA:100.11@RTC100.11.20067913",localShare100_11Rows x⟩
  | .localShare100_6 x => ⟨"CA:100.6@RTC100.6.1994116716",localShare100_6Rows x⟩
  | .localShare100_7 x => ⟨"CA:100.7@RTC100.7.19996112",localShare100_7Rows x⟩

abbrev areaDistributionRule := readPlan areaDistributionPlan
theorem areaDistribution_cases (k : String) (x : AreaDistributionQuestion) (v : Judgments TradeEffect) :
    resolve (areaDistributionRule k) x = some v ↔ permits (areaDistributionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
