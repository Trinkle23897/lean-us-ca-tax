import TaxLaw.InsurerClassificationFacts

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

-- Disjoint state counts at each permitted maximum. Rates are basis
-- points on January 1 of the issue year, ignoring nonforfeiture law.
abbrev StateRateBands := List (Nat × Nat)
def permittedCount (bands : StateRateBands) (rate : Nat) :=
  ((bands.filter (fun b => rate ≤ b.1)).map Prod.snd).sum
def prevailingRate (bands : StateRateBands) : Option Nat :=
  let enough := bands.filter (fun b => 26 ≤ permittedCount bands b.1)
  (enough.map Prod.fst).max?
theorem twenty_six_state_test :
    prevailingRate [(400,25),(350,25)] = some 350 ∧
    prevailingRate [(400,26),(350,24)] = some 400 ∧
    prevailingRate [(400,25)] = none := by decide +kernel

-- One line and issue vintage. All dollar components are disjoint.
-- The state comparison uses one year of simple interest. Entries
-- under §808(e) are subsets of gross paid or accrued distributions.
structure HolderDividend where
  issueYear : Nat
  exchangeFromSubstantiallySimilarPre1984 : Bool := false
  employeeWelfareGroup419e2 : Bool := false
  ordinary : Nat
  dependsOnExperienceOrManagement : Nat
  interestCredited : Nat
  interestBearingBase : Nat
  rates : StateRateBands
  premiumReduction : Nat
  experienceRefund : Nat
  addedToBenefits : Nat
  practiceChangedThisYear : Bool := false
  onlyAmountChanged : Bool := false
  otherwiseAccruedLater : Nat := 0
  reserve1983 : Nat := 0
  accruedBefore1984 : Nat := 0
  nondeductibleAdjustment809f : Nat := 0
  freshStartAlreadyUsed : Nat := 0
  classificationLineAndRateDataSupported : Bool
  deriving Repr, FromJson, ToJson

def assumedHolderInterest (x : HolderDividend) :=
  (x.interestBearingBase*(prevailingRate x.rates).getD 0+5000)/10000
def excessHolderInterest (x : HolderDividend) := x.interestCredited - assumedHolderInterest x
def grossHolderDividend (x : HolderDividend) :=
  x.ordinary + x.dependsOnExperienceOrManagement + excessHolderInterest x +
    x.premiumReduction + x.experienceRefund
def reinvestedByHolder (x : HolderDividend) := x.premiumReduction + x.addedToBenefits
def legacyPolicy (x : HolderDividend) :=
  x.issueYear < 1984 || x.exchangeFromSubstantiallySimilarPre1984
def freshStartLeft (x : HolderDividend) :=
  x.reserve1983 - x.accruedBefore1984 - x.nondeductibleAdjustment809f - x.freshStartAlreadyUsed
def legacyReduction (x : HolderDividend) :=
  if x.practiceChangedThisYear && !x.onlyAmountChanged && legacyPolicy x && !x.employeeWelfareGroup419e2
  then min (freshStartLeft x) x.otherwiseAccruedLater else 0
def holderDataValid (x : HolderDividend) :=
  x.classificationLineAndRateDataSupported && 0 < x.issueYear && x.issueYear ≤ 2025 &&
    (x.interestCredited == 0 || (prevailingRate x.rates).isSome) &&
    x.otherwiseAccruedLater ≤ grossHolderDividend x && reinvestedByHolder x ≤ grossHolderDividend x &&
    x.accruedBefore1984+x.nondeductibleAdjustment809f+x.freshStartAlreadyUsed ≤ x.reserve1983

def holderDividendRows (x : HolderDividend) : List Finding :=
  let ok := holderDataValid x
  let amount := amountIf ok
  let total := grossHolderDividend x
  let old := ok && legacyPolicy x
  let changed := old && x.practiceChangedThisYear && !x.onlyAmountChanged && !x.employeeWelfareGroup419e2
  let rate := prevailingRate x.rates
  [amount total ++ reviewIf (!ok) "Check the line and vintage, state counts, reinvestment and fresh-start balances.",
   amount (total - x.ordinary), amount x.dependsOnExperienceOrManagement,
   amount (excessHolderInterest x),amount x.premiumReduction,amount x.experienceRefund,
   amount (total-legacyReduction x),instructionIf ok "Distributions must be in policyholder capacity.",
   amount (excessHolderInterest x),amount x.interestCredited,amountIf (ok && rate.isSome) (assumedHolderInterest x),
   amount x.premiumReduction,amount x.experienceRefund,amount (reinvestedByHolder x),
   amount x.addedToBenefits,amount x.premiumReduction,
   instructionIf (ok && reinvestedByHolder x > 0) "Deemed distribution and premium returned to the insurer.",
   amountIf changed (legacyReduction x),instructionIf changed "Apply in the year the practice changed.",
   amountIf changed x.otherwiseAccruedLater,amountIf old (freshStartLeft x),
   instructionIf changed "Compute separately by line.",
   amountIf (ok && x.onlyAmountChanged) 0,amountIf (ok && !legacyPolicy x) 0,
   instructionIf (old && x.exchangeFromSubstantiallySimilarPre1984) "Carry original issue vintage through the exchange chain.",
   amountIf (ok && x.employeeWelfareGroup419e2) 0,
   instructionIf (ok && rate.isSome) "Use state limits for the applicable contract class.",
   ratioIf (ok && rate.isSome) (rate.getD 0) 10000,dateIf (ok && rate.isSome) ⟨x.issueYear,1,1⟩]

def annualHolder : HolderDividend :=
  {issueYear := 2019,ordinary := 16000,dependsOnExperienceOrManagement := 18000,
   interestCredited := 7000,interestBearingBase := 100000,rates := [(400,26),(350,24)],
   premiumReduction := 5000,experienceRefund := 3000,addedToBenefits := 5000,
   classificationLineAndRateDataSupported := true}
def changedHolder (exchange : Bool) :=
  {annualHolder with
    exchangeFromSubstantiallySimilarPre1984 := exchange,practiceChangedThisYear := true,
    otherwiseAccruedLater := 35000,reserve1983 := 30000,accruedBefore1984 := 3000,
    nondeductibleAdjustment809f := 1000,freshStartAlreadyUsed := 1500}
theorem reinvestment_separate_from_legacy_reduction :
    grossHolderDividend annualHolder = 45000 ∧ reinvestedByHolder annualHolder = 10000 ∧
    legacyReduction (changedHolder false) = 0 ∧ legacyReduction (changedHolder true) = 24500 ∧
    legacyReduction {changedHolder true with employeeWelfareGroup419e2 := true} = 0 := by decide +kernel
theorem adjustment_limited_to_acceleration (x : HolderDividend) :
    legacyReduction x ≤ x.otherwiseAccruedLater ∧ legacyReduction x ≤ freshStartLeft x := by
  unfold legacyReduction
  split <;> omega
end TaxLaw.CorporateEarningsLaw
