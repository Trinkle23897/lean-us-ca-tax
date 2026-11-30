import TaxLaw.FoundationCashUse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

structure CharityOperatingIncome where
  ordinaryIncludingExemptInterest : Nat
  imputed483OnBindingPre1970 : Nat := 0
  netShortGainsAfter1969Basis : Int := 0
  repayments : Nat := 0
  exemptAssetDispositionRecovery : Nat := 0
  unnecessarySetAside : Nat := 0
  additionalIncomeProductionCosts : Nat := 0
  deriving Repr, ToJson, FromJson

def CharityOperatingIncome.recovery (x : CharityOperatingIncome) :=
  x.repayments+x.exemptAssetDispositionRecovery+x.unnecessarySetAside

def CharityOperatingIncome.gross (x : CharityOperatingIncome) :=
  x.ordinaryIncludingExemptInterest-x.imputed483OnBindingPre1970+x.netShortGainsAfter1969Basis.toNat+x.recovery

structure ValuationRemedy where
  reasonableNonwillfulError : Bool := false
  electedFor2025 : Bool := false
  notifiedIRS : Bool := false
  separateCorrectingPayment : Option (Date × Nat) := none
  statutorySuspensionDays : Nat := 0
  secretaryExtensionDays : Nat := 0
  deriving Repr, ToJson, FromJson

structure DistributionHistory where
  lastObserved : Date
  firstTierNotice : Option Date := none
  firstTierAssessment : Option Date := none
  laterPaymentsAllocatedTo2025 : List (Date × Nat) := []
  valuation : ValuationRemedy := {}
  relief : CharityDuty.Remedy
  status : CharityDuty.Process
  deriving Repr, ToJson, FromJson

def DistributionHistory.closed (h : DistributionHistory) :=
  [h.firstTierAssessment,h.firstTierNotice].any (fun d => d.any (fun t => t.stamp≤h.lastObserved.stamp))

def DistributionHistory.taxPeriodEnds (h : DistributionHistory) :=
  [h.firstTierAssessment,h.firstTierNotice].foldl (fun (m : Date) next =>
    let d := next.getD m
    if d.stamp<m.stamp then d else m) h.lastObserved

def DistributionHistory.valuationDeadline (h : DistributionHistory) :=
  h.firstTierNotice.map (Statute.plusDays (90+h.valuation.statutorySuspensionDays+h.valuation.secretaryExtensionDays))

def DistributionHistory.errorsCured (h : DistributionHistory) : Nat :=
  let v := h.valuation
  let eligible := v.reasonableNonwillfulError && v.electedFor2025 && v.notifiedIRS
  match v.separateCorrectingPayment with
  | some (d,n) =>
    if eligible && d.valid && d.year>2025 && d.stamp≤h.lastObserved.stamp &&
        h.valuationDeadline.all (fun limit => d.stamp≤limit.stamp) then n else 0
  | none => 0

def DistributionHistory.paidThrough (h : DistributionHistory) (stamp : Nat) :=
  ((h.laterPaymentsAllocatedTo2025.filter (fun p => p.1.stamp≤stamp)).map (·.2)).sum

structure AnnualFoundation where
  earnings : FoundationInterest
  income : CharityOperatingIncome
  operation : FoundationOperation := {}
  quotes : List FoundationShares
  otherNonexemptUseAssets : Nat
  acquisitionDebt : Nat
  higherCashAuthorized : Nat := 0
  payments : List QualifiedCash
  inspectPayment : Nat := 0
  priorUndistributed2024 : Nat
  olderAvailableForElection : Nat := 0
  /-- Unused corpus contributions eligible under 4942(i) for 2020–24. -/
  fiveCarryoversOldestFirst : List Nat
  eligibleCorpusToCarryAfterRestrictions : Option Nat := none
  history : DistributionHistory
  deriving Repr, ToJson, FromJson

def AnnualFoundation.portfolio (s : AnnualFoundation) :=
  s.otherNonexemptUseAssets+(s.quotes.map (fun t => t.average-t.discount)).sum

def AnnualFoundation.adjustedCosts (s : AnnualFoundation) :=
  let e := s.earnings
  e.ordinaryInvestmentCosts+e.straightLine+e.costDepletion+s.income.additionalIncomeProductionCosts

def spendCarry : Nat → List Nat → List Nat
  | _, [] => []
  | n,a::rest => (a-n)::spendCarry (n-a) rest

structure DistributionLedger where
  investment : InvestmentResult
  exemptFrom4942 : Bool
  adjustedNet : Nat
  minimum : Nat
  totalBeforeExcess : Nat
  allocations : CashApplication
  previousCreditsUsed : Nat
  expired2020 : Nat
  carryTo2026 : List Nat
  remainingAtYearEnd : Nat
  valuationRelief : Nat
  exposedAtYearOpenFrom2027 : List Nat
  atTaxablePeriodClose : Nat
  duty : Option CharityDuty.Charges
  deriving Repr, DecidableEq, ToJson

def annualFoundation (s : AnnualFoundation) : Option DistributionLedger := do
  let p := s.operation
  let h := s.history
  guard (s.fiveCarryoversOldestFirst.length==5 && s.quotes.all (fun t => t.twelveMonthlyValues.length==12) &&
    p.assetTestQualifying≤p.assetTestAll && p.eligiblePublicAndOrganizationSupport≤p.noninvestmentSupport &&
    p.highestFromOneExemptSupporter≤p.eligiblePublicAndOrganizationSupport &&
    h.lastObserved.valid && h.lastObserved.stamp≥20251231 &&
    [h.firstTierNotice,h.firstTierAssessment].all (fun t => t.all (fun d => d.valid && d.year≥2027)) &&
    h.laterPaymentsAllocatedTo2025.all (fun t => t.1.valid && t.1.year>2025 && t.1.stamp≤h.lastObserved.stamp))
  let start ← foundationInterest s.earnings
  let q : CharityDuty.Payout := ⟨start.amounts,s.portfolio,s.acquisitionDebt,s.higherCashAuthorized,
    s.income.recovery,s.priorUndistributed2024,0,0,0,0,true⟩
  let minimum := CharityDuty.investmentMinimum q
  let payments := s.payments.mergeSort (fun a b => a.pay.stamp≤b.pay.stamp)
  let cash := (payments.map (·.counted)).sum
  let active := (payments.map (·.amountForActiveConduct)).sum
  let adjusted := s.income.gross-s.adjustedCosts
  let operations := p.ordinary minimum adjusted cash active
  let historic := p.normalTestPeriodEstablished && p.qualifyingLongTermFacilitiesSince19690526 && 3*active≥2*minimum
  let investment ← foundationInterest {s.earnings with operating4942j3 := operations}
  let required := minimum + s.income.recovery - s.earnings.subtitleTax -
    (if investment.amounts.domestic then investment.investmentLevy else 0)
  let exempt := investment.otherChapter42GenerallyExcluded || operations || historic
  let uses ← payments.foldlM (fun acc k => applyCash k s.priorUndistributed2024 required acc) {}
  let eligible := s.eligibleCorpusToCarryAfterRestrictions.getD uses.corpus
  guard (uses.otherPriorElections≤s.olderAvailableForElection && eligible≤uses.corpus)
  let needed := required-uses.current2025
  let offset := min needed s.fiveCarryoversOldestFirst.sum
  let unspent := spendCarry offset s.fiveCarryoversOldestFirst
  let missing := needed-offset
  let relief := min missing h.errorsCured
  let base := if exempt then 0 else missing-relief
  let endDay := h.taxPeriodEnds
  let years := List.range (endDay.year-2026)
  let initial := years.map (fun j => base-h.paidThrough ((2026+j)*10000+1231))
  let remains := base-h.paidThrough endDay.stamp
  let fullyPaid := h.paidThrough h.lastObserved.stamp≥base
  let effective := if fullyPaid then h.relief else {h.relief with completeLegalCorrectionAfter := none}
  let taxFacts : CharityDuty.Taxable := ⟨.undistributed,initial,remains,h.closed,false,false,false,effective,h.status,true⟩
  let tax := if initial.sum==0 then none else (CharityDuty.collect taxFacts).toOption
  return ⟨investment,exempt,adjusted,minimum,required,uses,offset,unspent.headD 0,unspent.drop 1++[eligible],
    missing,relief,initial,remains,tax⟩

def yearCashExample (beforeGrace : Bool) : AnnualFoundation := {
  earnings := endowedFoundation,income := {ordinaryIncludingExemptInterest := 550000},
  quotes := [⟨List.replicate 12 10000000,.blockage,1500000⟩],
  otherNonexemptUseAssets := 3000000,acquisitionDebt := 2000000,
  payments := [⟨⟨2025,9,1⟩,400000,.purposes170c2B,10000,0,0⟩],
  priorUndistributed2024 := 40000,fiveCarryoversOldestFirst := [10000,0,0,0,0],
  history := {
    lastObserved := ⟨2027,3,1⟩,
    laterPaymentsAllocatedTo2025 := [(if beforeGrace then ⟨2026,12,31⟩ else ⟨2027,1,1⟩,115550)],
    relief := ⟨none,0,none,false,false⟩,status := .proposed}}

theorem december_distribution_beats_new_year :
    (annualFoundation (yearCashExample true)).map (·.exposedAtYearOpenFrom2027) = some [0] ∧
    (annualFoundation (yearCashExample false)).map (·.exposedAtYearOpenFrom2027) = some [115550] := by decide +kernel

theorem new_distributions_apply_before_old_carry :
    (annualFoundation (yearCashExample false)).map (fun l =>
      (l.allocations.prior2024,l.allocations.current2025,l.previousCreditsUsed,l.minimum)) =
      some (40000,360000,10000,492500) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
