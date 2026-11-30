import TaxLaw.DividendDeductionScreens
import TaxLaw.CompanyDistributions

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (clause)

structure PropertyPayout where
  withRespectToStock : Bool
  completeLiquidation : Bool
  ownStockOrRights : Bool
  otherPropertySubjectToSubpartA : Bool
  assets : Payout.Assets
  partnershipOrTrustInterest : Bool := false
  regulatoryLossToDisregard : Nat := 0
  deriving Repr, FromJson, ToJson
def covered311 (p : PropertyPayout) := p.withRespectToStock && !p.completeLiquidation
def subjected311 (p : PropertyPayout) :=
  covered311 p && !p.ownStockOrRights && p.otherPropertySubjectToSubpartA
def gain311 (p : PropertyPayout) :=
  if subjected311 p then
    let ignored := if p.partnershipOrTrustInterest then p.regulatoryLossToDisregard else 0
    Payout.price p.assets+ignored-p.assets.assetBasis
  else 0
theorem core_distribution_gain (p : PropertyPayout)
    (applies : subjected311 p) (ordinary : p.regulatoryLossToDisregard = 0) :
    gain311 p = Payout.corporateGain p.assets := by
  simp [gain311,applies,ordinary,Payout.corporateGain]
def encumberedPayout : PropertyPayout :=
  ⟨true,false,false,true,⟨0,800,900,0,0,700,300⟩,false,0⟩
theorem liability_gain :
    gain311 encumberedPayout = 100 ∧
    gain311 {encumberedPayout with assets := {encumberedPayout.assets with otherLiabilityAssumed := 200}} = 0 ∧
    Payout.amount encumberedPayout.assets = 0 := by decide +kernel
def propertyRows (p : PropertyPayout) : List Finding :=
  let ok := covered311 p
  let prop := subjected311 p
  let appreciated := prop && gain311 p > 0
  [[clause ok appreciated (.dollars 0)],
   amountIf (ok && p.ownStockOrRights) 0, amountIf (ok && !p.ownStockOrRights && !appreciated) 0,
   instructionIf appreciated "Recognize corporate gain.",
   amountIf prop p.assets.distributedFMV,
   amountIf appreciated (Payout.price p.assets-p.assets.assetBasis),
   amountIf appreciated (gain311 p), amountIf prop (Payout.price p.assets),
   amountIf (prop && p.partnershipOrTrustInterest) p.regulatoryLossToDisregard]

-- One shareholder payment in an ordered distribution ledger. RIC
-- amounts and available E&P are those assigned to this class. Earlier
-- amounts exclude this payment. Accumulated distributions already
-- charged, temporary §312(i) increases and PHC caps are supplied for
-- this event. Pro rata current E&P uses differences of rounded running
-- totals so a year's allocations conserve the full available amount.
structure DividendLedger where
  opens : Date
  closes : Date
  paid : Date
  amount : Nat
  totalOrdinaryDistributions : Nat
  beforeJanuary : Nat
  earlierDistributions : Nat
  accumulatedAfterFeb1913 : Int
  annualCurrentEPBeforeDistributions : Int
  priorChargeToAccumulated : Nat
  actualCurrentEPWhenPaid : Option Int := none
  specialLoanIncrease312i : Nat := 0
  propertyOrDeemed301 : Bool := true
  policyholderDividendSubchapterL : Bool := false
  personalHoldingThisYear : Bool := false
  phcYear563bOr547 : Bool := false
  remainingUndistributedBefore316b2 : Nat := 0
  liquidating : Bool := false
  planAdopted : Option Date := none
  corporateRecipient : Bool := false
  designatedWithProperNotice : Nat := 0
  allocableUndistributedBefore562b : Nat := 0
  deficiency860f : Nat := 0
  regulatedInvestmentCompany : Bool := false
  allocationsAndPriorChargesVerified : Bool
  deriving Repr, FromJson, ToJson
def earningsDistribution (s : DividendLedger) :=
  s.propertyOrDeemed301 && !s.liquidating && !s.policyholderDividendSubchapterL
def fiscalPreference (s : DividendLedger) :=
  s.regulatedInvestmentCompany && s.closes.year > s.opens.year &&
    s.totalOrdinaryDistributions > Payout.pool s.accumulatedAfterFeb1913 s.annualCurrentEPBeforeDistributions
def provisionalCurrent (s : DividendLedger) (paid : Nat) :=
  let total := s.totalOrdinaryDistributions
  let available := min total s.annualCurrentEPBeforeDistributions.toNat
  if fiscalPreference s then
    let early := min s.beforeJanuary available
    DRD.ratio (min paid s.beforeJanuary) s.beforeJanuary early +
      DRD.ratio (paid-s.beforeJanuary) (total-s.beforeJanuary) (available-early)
  else DRD.ratio paid total available
def currentDividend (s : DividendLedger) :=
  if earningsDistribution s then
    min s.amount (provisionalCurrent s (s.earlierDistributions+s.amount) - provisionalCurrent s s.earlierDistributions)
  else 0
def lossAtPayment (s : DividendLedger) : Int :=
  if s.annualCurrentEPBeforeDistributions ≥ 0 then 0 else
    let elapsed := civilDay s.paid - civilDay s.opens
    let year := civilDay s.closes+1 - civilDay s.opens
    s.actualCurrentEPWhenPaid.getD (-(DRD.ratio elapsed year (-s.annualCurrentEPBeforeDistributions).toNat : Int))
def previousDividend (s : DividendLedger) :=
  if earningsDistribution s then
    min (s.amount-currentDividend s)
      (s.accumulatedAfterFeb1913-s.priorChargeToAccumulated+lossAtPayment s+s.specialLoanIncrease312i).toNat
  else 0
def regular316 (s : DividendLedger) := currentDividend s + previousDividend s
def phcReceipts (s : DividendLedger) := s.personalHoldingThisYear || s.phcYear563bOr547
def inLiquidatingWindow (s : DividendLedger) :=
  s.liquidating && s.planAdopted.any (fun start => start.stamp ≤ s.paid.stamp &&
    s.paid.stamp ≤ (ISO.afterMonths start 24).stamp)
def additionalHolding (s : DividendLedger) :=
  if !phcReceipts s || s.policyholderDividendSubchapterL then 0
  else if earningsDistribution s then
    min (s.amount-regular316 s) s.remainingUndistributedBefore316b2
  else if inLiquidatingWindow s && !s.corporateRecipient then
    min (min s.amount s.designatedWithProperNotice)
      (min s.allocableUndistributedBefore562b s.remainingUndistributedBefore316b2)
  else 0
def dividend316 (s : DividendLedger) :=
  max (regular316 s+additionalHolding s) (min s.amount s.deficiency860f)
def valid316 (s : DividendLedger) :=
  s.allocationsAndPriorChargesVerified && s.opens.valid && s.closes.valid && s.paid.valid &&
    s.opens.stamp ≤ s.paid.stamp && s.paid.stamp ≤ s.closes.stamp && s.closes.year ≤ s.opens.year+1 &&
    s.deficiency860f ≤ s.amount && s.designatedWithProperNotice ≤ s.amount &&
    s.planAdopted.all (fun d => d.valid && (ISO.afterMonths d 24).valid) &&
    (!earningsDistribution s || (s.earlierDistributions+s.amount ≤ s.totalOrdinaryDistributions &&
      (!fiscalPreference s || (s.beforeJanuary ≤ s.totalOrdinaryDistributions &&
        if s.paid.year == s.opens.year then s.earlierDistributions+s.amount ≤ s.beforeJanuary
        else s.earlierDistributions ≥ s.beforeJanuary))))

theorem recognized_once (s : DividendLedger) : dividend316 s ≤ s.amount := by
  have h : currentDividend s ≤ s.amount := by unfold currentDividend; split <;> omega
  have r : regular316 s ≤ s.amount := by unfold regular316 previousDividend; split <;> omega
  by_cases b : earningsDistribution s
  · simp only [dividend316,additionalHolding,b,↓reduceIte]
    split <;> omega
  · have empty : regular316 s = 0 := by simp [regular316,currentDividend,previousDividend,b]
    simp only [dividend316,additionalHolding,b,empty,Bool.false_eq_true,↓reduceIte]
    split <;> (try split) <;> omega

def fiscalFund : DividendLedger :=
  {opens := ⟨2024,7,1⟩, closes := ⟨2025,6,30⟩, paid := ⟨2025,1,1⟩, amount := 60,
   totalOrdinaryDistributions := 100, beforeJanuary := 40, earlierDistributions := 40,
   accumulatedAfterFeb1913 := -20, annualCurrentEPBeforeDistributions := 50,priorChargeToAccumulated := 0,
   regulatedInvestmentCompany := true,allocationsAndPriorChargesVerified := true}
theorem two_sides_of_january :
    valid316 fiscalFund ∧ dividend316 fiscalFund = 10 ∧
    dividend316 {fiscalFund with paid := ⟨2024,12,31⟩, earlierDistributions := 0,amount := 40} = 40 ∧
    dividend316 {fiscalFund with regulatedInvestmentCompany := false} = 30 := by decide +kernel

def dividendRows (s : DividendLedger) : List Finding :=
  let ok := valid316 s
  let regular := ok && earningsDistribution s
  let holding := ok && phcReceipts s
  let liquid := holding && inLiquidatingWindow s
  let person := liquid && !s.corporateRecipient
  [[clause (ok ∧ ¬s.policyholderDividendSubchapterL) False (.dollars (dividend316 s)),
    clause (¬ok) False (.review "Verify ordered distributions, dates, E&P, deficiency and holding-company allocations.")],
   amountIf regular (previousDividend s),amountIf regular (currentDividend s),
   amountIf regular (regular316 s),
   instructionIf s.policyholderDividendSubchapterL "Apply the subchapter L policyholder rules.",
   instructionIf holding "Apply the extended dividend definition.",
   instructionIf (holding && s.personalHoldingThisYear) "Personal holding company in the distribution year.",
   instructionIf (holding && s.phcYear563bOr547) "Personal holding company in the earlier §563(b) or §547 year.",
   amountIf holding (additionalHolding s), amountIf liquid s.amount,
   amountIf person s.amount, amountIf person s.designatedWithProperNotice,
   amountIf person s.allocableUndistributedBefore562b, amountIf (ok && s.deficiency860f > 0) s.deficiency860f,
   amountIf (regular && fiscalPreference s) (min s.beforeJanuary s.annualCurrentEPBeforeDistributions.toNat)]
end TaxLaw.CorporateEarningsLaw
