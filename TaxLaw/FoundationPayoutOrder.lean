import TaxLaw.AnnualFoundationDistribution

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def qualifiedGrantRows (p : Option QualifiedCash) : TradeRows :=
  let s := p.bind (fun a => match a.purpose with | .reserve r => some r | _ => none)
  let g := p.bind (fun a => match a.purpose with | .contribution c => some c | _ => none)
  let x := s.getD {approvedPaymentWithinFiveYears := false,extendsBeyondCurrentYear := false,betterProjectIfReservedApproved := false}
  let z := g.getD {}
  let count : Nat := (p.map (·.counted)).getD 0
  let direct := p.any (fun a => match a.purpose with | .purposes170c2B | .contribution _ => true | _ => false)
  let property := p.any (fun a => match a.purpose with | .exemptAsset => true | _ => false)
  let reserve := valueIf s.isSome count
  let restored := valueIf (s.isSome && x.cure) x.timelyCashMakeup
  let support := g.isSome && z.supportType != .other
  let typ := fun t => traceIf (support && z.supportType==t) "Supporting organization"
  [[valueIf p.isSome count],[valueIf direct count],[valueIf property count],
   [reserve],[reserve],[traceIf x.betterProjectIfReservedApproved "Suitability approved"],
   [traceIf x.extendsBeyondCurrentYear "Incomplete project"],[valueIf s.isSome x.cashRequiredCurrentYear],
   [ratioIf s.isSome x.startup 5],[valueIf s.isSome x.short],
   [traceIf x.excusedReasonableLapse "Reasonable cause"],[restored],[restored],
   [valueIf s.isSome x.excessCashWithinFiveYears],[countIf s.isSome 5],
   [traceIf x.secretaryExtendedPaymentForGoodCause "Extended payout for good cause"],
   [valueIf (g.isSome && (z.controlByDonorOrDisqualified || z.privateNonoperating)) count],
   [valueIf g.isSome z.matchingCorpusAmountsPaidByEndOfNextYear],
   [traceIf z.adequateEvidenceOfRedistribution "Redistribution documented"],
   [valueIf z.supportBar 0],[typ .otherIII],[valueIf (support && z.supportBar) 0],
   [valueIf (support && z.disqualifiedControlsSupportedOrSupporting) 0],[valueIf (support && z.regulationsBar) 0],
   [typ .typeI,typ .typeII],[typ .typeI],[typ .typeII],[typ .integratedIII]]

def annualFoundationRows (s : AnnualFoundation) : TradeRows :=
  let r := annualFoundation s
  let h := s.history
  let v := h.valuation
  let inc := s.income
  let o := s.operation
  let pay := s.payments[s.inspectPayment]?
  let value := fun (get : DistributionLedger → Nat) => valueIf r.isSome ((r.map get).getD 0 : Nat)
  let tax := r.bind (·.duty)
  let first := ratioIf tax.isSome ((tax.map (·.firstCents)).getD 0 : Nat) 100
  let second := ratioIf tax.isSome ((tax.map (·.secondCents)).getD 0 : Nat) 100
  let operating := r.any (·.investment.amounts.operations4942j3)
  let exempt := traceIf (r.any (·.exemptFrom4942)) "Distribution levy inapplicable"
  let restored := value (·.valuationRelief)
  let gap := value (·.remainingAtYearEnd)
  let due := value (·.totalBeforeExcess)
  let minimum := value (·.minimum)
  let discount := fun k : BlockConstraint => valueIf r.isSome
    (((s.quotes.filter (fun q => q.impairment==k)).map (·.discount)).sum : Nat)
  let assets := valueIf r.isSome s.portfolio
  let costs := valueIf r.isSome s.adjustedCosts
  let short := valueIf r.isSome inc.netShortGainsAfter1969Basis.toNat
  let adjusted := value (·.adjustedNet)
  let carry := value (·.previousCreditsUsed)
  let cash := (s.payments.map (·.counted)).sum
  let active := (s.payments.map (·.amountForActiveConduct)).sum
  let endowmentTest := r.any (fun q => 3*active≥2*q.minimum)
  let term := dateIf r.isSome h.taxPeriodEnds
  let deadline := h.valuationDeadline
  [[first],[exempt],[restored],[traceIf v.reasonableNonwillfulError "Excused misvaluation"],[restored],
   [traceIf v.notifiedIRS "IRS notified"],[traceIf v.electedFor2025 "Elected allocation"],[second],
   [gap],[due],[value (·.allocations.current2025)],[due],
   [minimum,valueIf r.isSome inc.recovery],[value (fun z =>
     s.earnings.subtitleTax + if z.investment.amounts.domestic then z.investment.investmentLevy else 0)],
   [minimum],[assets],[valueIf r.isSome s.acquisitionDebt],
   [valueIf r.isSome ((s.quotes.map (·.average)).sum : Nat)],
   [valueIf r.isSome ((s.quotes.map (·.discount)).sum : Nat)],[discount .blockage],[discount .closelyHeld],
   [discount .forcedSale],[ratioIf r.isSome 1 10],
   [adjusted],[valueIf r.isSome inc.gross],[costs],[valueIf r.isSome inc.gross],
   [valueIf r.isSome s.earnings.interest103],[short],[valueIf r.isSome inc.recovery],
   [valueIf r.isSome inc.repayments],[valueIf r.isSome inc.exemptAssetDispositionRecovery],
   [valueIf r.isSome inc.unnecessarySetAside],[valueIf r.isSome inc.imputed483OnBindingPre1970],
   [costs],[costs],[valueIf r.isSome s.earnings.allocatedToTaxFreeIncome],[short]] ++ qualifiedGrantRows pay ++
  [[valueIf r.isSome cash],[value (·.allocations.prior2024)],[value (·.allocations.current2025)],
   [value (·.allocations.corpus)],[dateIf pay.isSome ((pay.map (·.pay)).getD ⟨0,0,0⟩)],
   [value (·.allocations.otherPriorElections),valueIf pay.isSome ((pay.map (·.electCorpus)).getD 0 : Nat)],
   [carry],[valueIf r.isSome (s.fiveCarryoversOldestFirst.sum : Nat)],[due],[carry],
   [value (·.expired2020),countIf r.isSome 5],
   [term],[term],[dateIf h.firstTierNotice.isSome (h.firstTierNotice.getD h.lastObserved)],
   [dateIf h.firstTierAssessment.isSome (h.firstTierAssessment.getD h.lastObserved)],
   [dateIf deadline.isSome (deadline.getD h.lastObserved)],[countIf deadline.isSome v.statutorySuspensionDays],
   [countIf deadline.isSome v.secretaryExtensionDays],[traceIf operating "Operating foundation"],
   [valueIf r.isSome active],[adjusted],[minimum],
   [ratioIf o.assetTest o.assetTestQualifying o.assetTestAll],[valueIf endowmentTest active],
   [valueIf o.supportTest o.eligiblePublicAndOrganizationSupport],
   [valueIf (r.any (fun z => cash>z.minimum)) cash],
   [traceIf (o.functionallyRelatedActivity || o.functionallyRelatedTrade) "Functionally related"],
   [traceIf o.functionallyRelatedTrade "Related business"],[traceIf o.functionallyRelatedActivity "Activity within related aggregate"],
   [traceIf (o.normalTestPeriodEstablished && o.qualifyingLongTermFacilitiesSince19690526 && endowmentTest) "Section-specific operating treatment"]]

def privatePayoutRule (k : String) (x : AnnualFoundation) : Option (Resolution DistributionLedger) := do
  guard (["US:4942","US:4940"].contains k)
  let r ← annualFoundation x
  return .onlyWhen true r r

theorem privatePayout_exact (k : String) (x : AnnualFoundation) (r : DistributionLedger) :
    resolve (privatePayoutRule k) x = some r ↔ permits (privatePayoutRule k) x r :=
  prescribed_effect _ _ _

inductive PrivateDistribution where
  | payout (facts : AnnualFoundation)
  deriving Repr, ToJson, FromJson

def distributionDutyPlan : PrivateDistribution → Plan TradeEffect
  | .payout x => ⟨"US:4942",annualFoundationRows x⟩

abbrev distributionDutyRule := readPlan distributionDutyPlan
theorem distributionDuty_cases (k : String) (x : PrivateDistribution) (v : Judgments TradeEffect) :
    resolve (distributionDutyRule k) x = some v ↔ permits (distributionDutyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
