import TaxLaw.FoundationParties

namespace TaxLaw.CharityDuty
open SourceReading Lean

structure Investment where
  domestic : Bool
  exempt501a : Bool
  unrelatedIfExempt : Nat
  actualSubtitleA : Nat
  grossInvestmentNotIn511 : Nat
  grossInvestmentUSSource : Nat
  netCapitalNoCarries : Int
  ordinaryNecessaryCosts : Nat
  operations4942j3 : Bool
  yearsPublicOrEarlierException : Nat
  independentShareOfBroadBoardBP : Nat
  noDisqualifiedOfficer : Bool
  supportedOutsideUS : Bool
  deriving Repr, ToJson, FromJson
def exemptOperating (i : Investment) :=
  i.operations4942j3 && i.yearsPublicOrEarlierException ≥ 10 &&
    i.independentShareOfBroadBoardBP ≥ 7500 && i.noDisqualifiedOfficer
def netInvestment (i : Investment) :=
  i.grossInvestmentNotIn511 + i.netCapitalNoCarries.toNat - i.ordinaryNecessaryCosts
def ordinary139 (i : Investment) := DRD.ratio 139 10000 (netInvestment i)
def foundationTax (q : Investment) :=
  if !q.domestic then DRD.ratio 4 100 q.grossInvestmentUSSource
  else if exemptOperating q then 0 else if q.exempt501a then ordinary139 q
  else ordinary139 q + q.unrelatedIfExempt - q.actualSubtitleA
def pfTax : Article "US:4940" := ⟨direct Investment.domestic foundationTax⟩
def foreignPF : Article "US:4948" :=
  ⟨direct (fun q => !q.domestic) (fun q =>
    (foundationTax q,q.supportedOutsideUS,"separate prohibited-transaction limitation remains"))⟩

theorem excess_loss_unused (i : Investment) (loss : Int) (h : loss ≤ 0) :
    netInvestment {i with netCapitalNoCarries := loss} =
      netInvestment {i with netCapitalNoCarries := 0} := by simp [netInvestment]; omega

structure Payout where
  investment : Investment
  noncharitableAvValueAfterDiscounts : Nat
  acquisitionDebt : Nat
  higherApprovedCash : Nat
  recoveries : Nat
  undistributedImmediatelyPrior : Nat
  qualifyingCurrent : Nat
  approvedUnusedFiveYears : Nat
  distributionsNextYearAllocatedToThisYear : Nat
  otherValuationException : Nat
  completeNoElectionsExclusionsOrOverlappingAmounts : Bool
  deriving Repr, ToJson, FromJson

def investmentMinimum (x : Payout) :=
  let net := x.noncharitableAvValueAfterDiscounts-x.acquisitionDebt
  let cash := max x.higherApprovedCash (DRD.ratio 15 1000 net)
  DRD.ratio 5 100 (net-cash)
def distributable (x : Payout) :=
  investmentMinimum x + x.recoveries - foundationTax x.investment - x.investment.actualSubtitleA
def toPrior (s : Payout) := min s.qualifyingCurrent s.undistributedImmediatelyPrior
def toCurrent (s : Payout) := min (s.qualifyingCurrent-toPrior s) (distributable s)
def missingCurrent (p : Payout) :=
  distributable p - toCurrent p - p.approvedUnusedFiveYears

structure DistributionNeed where
  netInvestment : Nat
  exemptOperating : Bool
  investmentTax : Nat
  minimumReturn : Nat
  distributable : Nat
  appliedToPrior : Nat
  appliedToCurrent : Nat
  toCorpus : Nat
  undistributedAtYearEnd : Nat
  exposedAfterGrace : Nat
  tentativeFirstTaxCents : Nat
  deriving Repr, ToJson, DecidableEq

def need (q : Payout) : DistributionNeed :=
  let i := q.investment
  let gap := missingCurrent q
  let after := if i.operations4942j3 then 0 else
    gap-q.distributionsNextYearAllocatedToThisYear-q.otherValuationException
  ⟨netInvestment i,exemptOperating i,foundationTax i,investmentMinimum q,distributable q,
    toPrior q,toCurrent q,q.qualifyingCurrent-toPrior q-toCurrent q,gap,after,chargeCents after 3000⟩
def isDomesticPayout (p : Payout) :=
  p.completeNoElectionsExclusionsOrOverlappingAmounts && p.investment.domestic &&
    p.investment.independentShareOfBroadBoardBP ≤ 10000 &&
    p.higherApprovedCash ≤ p.noncharitableAvValueAfterDiscounts-p.acquisitionDebt
def requirement : Article "US:4942" := ⟨direct isDomesticPayout need⟩
def grantPlan (p : Payout) : Except String DistributionNeed :=
  if isDomesticPayout p then .ok (need p) else
    .error "Verify asset valuation, debts, qualifying distributions, excess distribution carries, operating status, exclusions, taxes, refunds and first day within the taxable period."
theorem ordering_and_conservation (s : Payout) :
    (need s).appliedToPrior+(need s).appliedToCurrent+(need s).toCorpus = s.qualifyingCurrent ∧
    (s.qualifyingCurrent ≤ s.undistributedImmediatelyPrior → (need s).appliedToCurrent = 0) := by
  simp only [need,toCurrent,toPrior]; omega

def disbursement (following := 0) : Payout :=
  let i : Investment := ⟨true,true,0,0,550000,500000,-50000,50000,false,10,7500,true,false⟩
  ⟨i,12000000,2000000,0,0,40000,400000,0,following,0,true⟩

theorem remaining_after_grace :
    (need (disbursement 0)).investmentTax = 6950 ∧
    (need (disbursement 125550)).exposedAfterGrace = 0 ∧
    (need (disbursement 125549)).tentativeFirstTaxCents = 30 :=
    by decide +kernel

structure Ownership where
  totalOneClass : Nat
  held : Nat
  othersDisqualified : Nat
  relatedFoundationsWithinOthers : Nat
  independentControlEstablished : Bool
  businessFunctionallyRelated : Bool
  passiveGrossBP : Nat
  grantPeriodOrIndependentOperatorException : Bool
  price : Nat
  attributionValueHighestDateAndAllSectionsChecked : Bool
  deriving Repr, ToJson, FromJson
def votingLimit (p : Ownership) :=
  if p.independentControlEstablished && 100*(p.held+p.othersDisqualified) ≤ 35*p.totalOneClass
  then 35 else 20
def spare (p : Ownership) :=
  p.businessFunctionallyRelated || p.passiveGrossBP ≥ 9500 ||
    p.grantPeriodOrIndependentOperatorException ||
    100*(p.held+p.relatedFoundationsWithinOthers) ≤ 2*p.totalOneClass
def excessUnits (s : Ownership) :=
  if spare s then 0 else s.held - (votingLimit s*s.totalOneClass/100-s.othersDisqualified)
def validUnits (z : Ownership) :=
  z.attributionValueHighestDateAndAllSectionsChecked && z.totalOneClass > 0 &&
    z.held+z.othersDisqualified ≤ z.totalOneClass &&
    z.relatedFoundationsWithinOthers ≤ z.othersDisqualified && z.passiveGrossBP ≤ 10000
structure Excess where
  combinedVotingLimit : Nat
  exceptionsApply : Bool
  shares : Nat
  value : Nat
  firstCents : Nat
  deriving Repr, ToJson, DecidableEq
def holdingBill (x : Ownership) : Excess :=
  let share := excessUnits x
  ⟨votingLimit x,spare x,share,share*x.price,chargeCents (share*x.price) 1000⟩
def excessShares : Article "US:4943" := ⟨direct validUnits holdingBill⟩
def calculateExcess (s : Ownership) : Except String Excess :=
  if validUnits s then .ok (holdingBill s) else
    .error "Requires one indivisible equal-vote and equal-value class, peak excess date, final attribution and acquisition grace/support exceptions."
def shares (amount : Nat) (established := false) : Ownership :=
  ⟨10000,amount,2200,0,established,false,3500,false,160,true⟩

theorem holdings_exceptions :
    excessUnits (shares 200) = 0 ∧ excessUnits (shares 201) = 201 ∧
    excessUnits (shares 201 true) = 0 := by decide +kernel
end TaxLaw.CharityDuty
