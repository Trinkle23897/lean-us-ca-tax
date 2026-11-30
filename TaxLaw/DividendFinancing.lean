import TaxLaw.DividendDeductionScreens

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (clause)

-- Each item is a distinct directly attributable liability, split as
-- principal changes. Short proceeds run from receipt through closing,
-- inclusive. Basis is summed in the same dollar-days as principal.
structure PortfolioDebt where
  first : Date
  through : Date
  principal : Nat
  shortSaleProceeds : Bool := false
  deriving Repr, FromJson, ToJson
structure Portfolio where
  acquisition : Date
  exDay : Date
  previousEx : Option Date := none
  actualAtStartEx : DRD.Stake
  fiveOrFewerCorporate : List DRD.Stake := []
  disregarded1504a4AndOwnershipEstablished : Bool
  bank581 : Bool := false
  bankHoldingCompany1956 : Bool := false
  optionAdditionalVoteBP : Nat := 0
  liabilities : List PortfolioDebt := []
  establishedBasisDollarDays : Nat
  deductibleInterestAndShortCosts : Nat
  separateObligor : Bool := false
  qualified243b : Bool := false
  sbic : Bool := false
  stake243c : DRD.Stake
  eligibleDividendBeforeDebt : Nat
  deriving Repr, FromJson, ToJson

def yearEarlier (p : Portfolio) := {p.exDay with year := p.exDay.year-1}
def baseStarts (p : Portfolio) :=
  let prev := p.previousEx.getD (yearEarlier p)
  if (yearEarlier p).stamp < prev.stamp then prev else yearEarlier p
def coveredFrom (p : Portfolio) := max (civilDay p.acquisition) (civilDay (baseStarts p))
def coveredDays (p : Portfolio) := civilDay p.exDay-coveredFrom p
def debtDays (p : Portfolio) (d : PortfolioDebt) :=
  min (civilDay p.exDay) (civilDay d.through+1) - max (coveredFrom p) (civilDay d.first)
def debtWeight (p : Portfolio) (short : Bool) :=
  ((p.liabilities.filter (fun d => d.shortSaleProceeds == short)).map
    (fun d => debtDays p d * d.principal)).sum
def bankOption (p : Portfolio) :=
  (p.bank581 || p.bankHoldingCompany1956) && p.actualAtStartEx.valueBP ≥ 8000
def voteAdjusted (p : Portfolio) : DRD.Stake :=
  let addition := if bankOption p then p.optionAdditionalVoteBP else 0
  {p.actualAtStartEx with voteBP := p.actualAtStartEx.voteBP + addition}
def corporateHoldings (p : Portfolio) : DRD.Stake :=
  ⟨(p.fiveOrFewerCorporate.map DRD.Stake.voteBP).sum,(p.fiveOrFewerCorporate.map DRD.Stake.valueBP).sum⟩
def finance (p : Portfolio) : DRD.Financing :=
  ⟨voteAdjusted p,p.fiveOrFewerCorporate.length ≤ 5 && DRD.held (corporateHoldings p) 5000,
   debtWeight p false + debtWeight p true,p.establishedBasisDollarDays,p.deductibleInterestAndShortCosts⟩
def portfolioOk (p : Portfolio) :=
  p.disregarded1504a4AndOwnershipEstablished && !p.separateObligor && p.acquisition.valid &&
  p.exDay.valid && (yearEarlier p).valid && coveredDays p > 0 &&
  (p.previousEx.all (fun d => d.valid && d.stamp < p.exDay.stamp)) &&
  DRD.validStake (voteAdjusted p) && DRD.validStake p.stake243c &&
  p.fiveOrFewerCorporate.length ≤ 5 && DRD.validStake (corporateHoldings p) &&
  ((finance p).portfolioDebtAverage == 0 || p.establishedBasisDollarDays > 0) &&
  p.liabilities.all (fun d => d.first.valid && d.through.valid && d.first.stamp ≤ d.through.stamp)
def debtExcepted (p : Portfolio) := p.qualified243b || p.sbic
def amountUnfinanced (p : Portfolio) :=
  if debtExcepted p then p.eligibleDividendBeforeDebt
  else DRD.ratio (DRD.basicRate p.stake243c) 100 p.eligibleDividendBeforeDebt
def debtReduction (p : Portfolio) (nominal : Nat) :=
  if debtExcepted p then 0 else DRD.financed (finance p) nominal

theorem limited_to_cost (p : Portfolio) (n : Nat) :
    debtReduction p n ≤ p.deductibleInterestAndShortCosts ∧ debtReduction p n ≤ n := by
  unfold debtReduction
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact DRD.interest_maximum (finance p) n
theorem shorter_period (p : Portfolio) (d : PortfolioDebt) :
    debtDays p d ≤ coveredDays p := by unfold debtDays coveredDays; omega

def financedExample : Portfolio :=
  { acquisition := ⟨2024,7,31⟩, exDay := ⟨2025,4,1⟩, previousEx := some ⟨2025,3,1⟩,
    actualAtStartEx := ⟨2000,8000⟩, disregarded1504a4AndOwnershipEstablished := true,
    bank581 := true, optionAdditionalVoteBP := 2999, stake243c := ⟨2000,8000⟩,
    liabilities := [⟨⟨2025,3,17⟩,⟨2025,4,5⟩,6200,true⟩],
    establishedBasisDollarDays := 310000, deductibleInterestAndShortCosts := 80,
    eligibleDividendBeforeDebt := 1000 }
theorem option_vote_boundary :
    let p := financedExample
    portfolioOk p ∧ coveredDays p = 31 ∧ (finance p).portfolioDebtAverage = 93000 ∧
    amountUnfinanced p = 650 ∧ debtReduction p 650 = 80 ∧
    debtReduction {p with optionAdditionalVoteBP := 3000} 650 = 0 :=
  by decide +kernel

def portfolioRows (p : Portfolio) : List Finding :=
  let ok := portfolioOk p
  let f := finance p
  let w := f.stakeOnExDate
  let counted := DRD.portfolioStock f
  let subject := ok && counted && f.portfolioDebtAverage > 0 && !debtExcepted p
  let full := amountUnfinanced p
  let reduction := debtReduction p full
  let test := fun (b : Bool) => instructionIf (ok && b)
  [[clause ok False (.dollars (full-reduction)),
    clause (¬ok) False (.review "Verify continuous ownership, ex-dates, directly attributable balances, options and §7701(f).")],
   shareIf subject (p.eligibleDividendBeforeDebt * DRD.basicRate p.stake243c) 100,
   shareIf subject (full * (f.averageAdjustedBasis - f.portfolioDebtAverage)) f.averageAdjustedBasis,
   amountIf (ok && debtExcepted p) 0,
   test p.qualified243b "Except a qualifying dividend.",
   test p.sbic "Except an operating small business investment company.",
   test true "Classify stock at the beginning of the ex-date.",
   test (counted && f.portfolioDebtAverage > 0) "Portfolio debt in the base period.",
   test counted "Portfolio stock.",
   test (DRD.held w 5000) "Excluded under the half ownership test.",
   test (w.voteBP ≥ 5000) "Voting power at least half.",
   test (w.valueBP ≥ 5000) "Value at least half.",
   test (DRD.held w 2000 && f.fiveCorporateHoldersAggregateVoteAndValueAtLeastHalf) "Excluded under the concentrated ownership test.",
   test (DRD.held w 2000) "At least one fifth of vote and value.",
   test f.fiveCorporateHoldersAggregateVoteAndValueAtLeastHalf "At most five corporate owners hold half of both.",
   test (bankOption p) "Count option shares in the voting-power test.",
   test (p.bank581 || p.bankHoldingCompany1956) "Apply special definitions for bank option ownership.",
   test p.bank581 "Bank under §581.",
   test p.bankHoldingCompany1956 "Bank holding company under §2(a) of the 1956 Act.",
   test true "Disregard §1504(a)(4) stock in ownership tests.",
   test counted "Determine average indebtedness over the applicable base period.",
   shareIf subject (full*f.portfolioDebtAverage) f.averageAdjustedBasis,
   shareIf subject f.portfolioDebtAverage (coveredDays p),
   shareIf subject f.averageAdjustedBasis (coveredDays p),
   [clause subject False (.days (coveredDays p))],
   shareIf subject (debtWeight p false) (coveredDays p),
   shareIf subject (debtWeight p true) (coveredDays p),
   [clause ok False (.date (baseStarts p))],
   [clause (ok ∧ p.previousEx.isSome) False (.date (p.previousEx.getD (baseStarts p)))],
   [clause ok False (.date (yearEarlier p))],
   amountIf ok reduction,
   [clause p.separateObligor False (.review "Apply §7701(f) interest disallowance or substitute regulatory treatment.")]]
end TaxLaw.CorporateEarningsLaw
