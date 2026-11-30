import TaxLaw.PaymentsAfterCorporateClose

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Norm Plan clause)

-- The starting figure is signed. Accrued ordinary federal income and
-- excess-profits taxes exclude both surcharges. The disjoint §275(a)(4)
-- and §960 amounts below were not already deducted in that figure.
structure BaseAdjustments where
  taxableIncome : Int
  incomeAndExcessProfitsAccrued : Nat
  foreignOrPossessionNotDeductible275 : Nat
  deemedPaid960Domestic : Nat
  ordinaryCharitableDeduction : Nat
  specialDeductionsIncluding248 : Nat
  organization248 : Nat
  nol172 : Nat
  deriving Repr, FromJson, ToJson

def accrued (a : BaseAdjustments) :=
  a.incomeAndExcessProfitsAccrued + a.foreignOrPossessionNotDeductible275 + a.deemedPaid960Domestic
def deniedVIII (a : BaseAdjustments) := a.specialDeductionsIncluding248-a.organization248
def basic (a : BaseAdjustments) (replacement170 : Nat) :=
  a.taxableIncome - accrued a + a.ordinaryCharitableDeduction - replacement170 + deniedVIII a + a.nol172

structure CapitalTax where
  netCapitalGain : Nat
  subtitleTaxesExceptThisPart : Nat
  taxesRecomputedWithoutGains : Nat
  deriving Repr, FromJson, ToJson
def attributableTax (g : CapitalTax) :=
  (g.subtitleTaxesExceptThisPart : Int) - g.taxesRecomputedWithoutGains
def netGainDeduction (g : CapitalTax) := ((g.netCapitalGain : Int) - attributableTax g).toNat

structure PriorCapitalYear where
  beginning : Date
  allowed535b6 : Nat
  reduction535b5B : Nat
  deriving Repr, FromJson, ToJson
def deductionsSince1984 (history : List PriorCapitalYear) :=
  ((history.filter (·.beginning.stamp > 19840718)).map (·.allowed535b6)).sum
def earlierReductions (history : List PriorCapitalYear) := (history.map (·.reduction535b5B)).sum
def nonrecaptured (history : List PriorCapitalYear) := deductionsSince1984 history - earlierReductions history

structure CreditFacts where
  mereHolding : Bool
  principallyEnumeratedPersonalServices : Bool
  groupAllocation1561 : Option Nat
  accumulatedAtPriorClose : Nat
  postYearDividendAssignedToPriorBy563a : Nat
  currentEP : Int
  reasonableNeedAfterPriorAccumulations : Nat
  recomputedPriorSubchapterCEP : Nat
  deriving Repr, FromJson, ToJson

def statutoryMinimum (f : CreditFacts) :=
  if !f.mereHolding && f.principallyEnumeratedPersonalServices then 150000 else 250000
def priorForCredit (f : CreditFacts) :=
  f.accumulatedAtPriorClose - f.postYearDividendAssignedToPriorBy563a
def minimumCredit (f : CreditFacts) :=
  let base := statutoryMinimum f
  min base (f.groupAllocation1561.getD base) - priorForCredit f
def reasonableRetention (f : CreditFacts) (paid : Nat) :=
  min (f.currentEP - paid).toNat f.reasonableNeedAfterPriorAccumulations
def earningsCredit (f : CreditFacts) (paid capital : Nat) :=
  if f.mereHolding then minimumCredit f
  else max (minimumCredit f) (reasonableRetention f paid - capital)

theorem operating_credit_floor (f : CreditFacts) (paid capital : Nat) :
    minimumCredit f ≤ earningsCredit f paid capital ∧
      (f.mereHolding → earningsCredit f paid capital = minimumCredit f) := by
  unfold earningsCredit
  split <;> simp_all
  exact Nat.le_max_left _ _

structure USReceipts where
  foreignPayerEP : Nat
  fromUSSources : Nat
  effectivelyConnected : Nat
  recipientUSOwnedForeign904h6 : Bool
  receivedOutOfEPOrAsInterestThroughAnyEntities : Nat
  deriving Repr, FromJson, ToJson
def sourcedUS (s : USReceipts) :=
  s.foreignPayerEP > 0 && 10*s.fromUSSources ≥ s.foreignPayerEP
def connectedUS (s : USReceipts) :=
  s.foreignPayerEP > 0 && 10*s.effectivelyConnected ≥ s.foreignPayerEP
def sourceSettled (s : USReceipts) :=
  s.fromUSSources ≤ s.foreignPayerEP && s.effectivelyConnected ≤ s.foreignPayerEP &&
    (s.foreignPayerEP == 0 || sourcedUS s || connectedUS s ||
     10*(s.fromUSSources+s.effectivelyConnected) < s.foreignPayerEP)
theorem source_overlap_review :
    sourceSettled ⟨100,0,10,true,300⟩ ∧ ¬sourceSettled ⟨100,8,7,true,300⟩ ∧
    sourceSettled ⟨100,2,7,true,300⟩ := by decide +kernel

structure AccumulatedItems where
  withoutCorporateCeiling170 : Nat
  credit : CreditFacts
  history : List PriorCapitalYear
  -- For the deduction, apply (b)(7) to gain but omit it in recomputing
  -- taxes without gain. Use only taxable ECI for a foreign corporation.
  domesticGain : CapitalTax
  foreignTaxableECIGain : Option CapitalTax
  lossWithout535b7A : Nat
  currentNetLossCarriedAsShortTermNext : Nat
  capitalLoss1212AppliedOnRegularReturn : Nat
  currentAbsorbedPrior535b7A : Nat
  shortGain : Nat
  available1212Carryover : Nat
  inclusion951a : Nat
  noOtherDeductionsAllowed : Bool
  adjusted951aInThatCase : Nat
  receipts : USReceipts
  deriving Repr, FromJson, ToJson

def capitalItems (x : AccumulatedItems) := x.foreignTaxableECIGain.getD x.domesticGain
def lossReduction (x : AccumulatedItems) :=
  min (nonrecaptured x.history) x.credit.accumulatedAtPriorClose
def immediateLoss (x : AccumulatedItems) :=
  if x.credit.mereHolding then 0 else x.lossWithout535b7A - lossReduction x
def holdingShortGain (x : AccumulatedItems) :=
  if x.credit.mereHolding then min x.shortGain x.available1212Carryover else 0
def consumedLoss (x : AccumulatedItems) :=
  if x.credit.mereHolding then 0 else x.currentAbsorbedPrior535b7A
def shareholderRelief (x : AccumulatedItems) :=
  if x.noOtherDeductionsAllowed then x.adjusted951aInThatCase else x.inclusion951a
def adjusted535 (a : BaseAdjustments) (x : AccumulatedItems) :=
  let basis := if x.noOtherDeductionsAllowed then a.taxableIncome
    else basic a x.withoutCorporateCeiling170 + x.capitalLoss1212AppliedOnRegularReturn -
      consumedLoss x - immediateLoss x - holdingShortGain x - netGainDeduction (capitalItems x)
  basis - shareholderRelief x
def accumulated535 (a : BaseAdjustments) (x : AccumulatedItems) (paid : Nat) :=
  if x.noOtherDeductionsAllowed then adjusted535 a x
  else adjusted535 a x - paid - earningsCredit x.credit paid (netGainDeduction (capitalItems x))

theorem either_capital_regime (x : AccumulatedItems) :
    (immediateLoss x = 0 ∧ consumedLoss x = 0) ∨ holdingShortGain x = 0 := by
  cases h : x.credit.mereHolding <;> simp [immediateLoss,consumedLoss,holdingShortGain,h]
theorem loss_and_reduction (x : AccumulatedItems) (operating : ¬ x.credit.mereHolding) :
    immediateLoss x + min x.lossWithout535b7A (lossReduction x) = x.lossWithout535b7A := by
  simp [immediateLoss,operating]

def accumulatedRows (a : BaseAdjustments) (x : AccumulatedItems) (paid : Nat) : Plan Effect :=
  let f := x.credit
  let s := x.receipts
  let g := capitalItems x
  let valid := a.organization248 ≤ a.specialDeductionsIncluding248 &&
    x.history.all (·.beginning.valid) && f.groupAllocation1561.all (· ≤ statutoryMinimum f)
  let applies := valid && !x.noOtherDeductionsAllowed
  let hold := f.mereHolding
  let credit := earningsCredit f paid (netGainDeduction g)
  let threshold := sourceSettled s && (sourcedUS s || connectedUS s)
  let accounting := fun n => [clause applies False (Effect.dollars n)]
  let loss := fun n => [clause applies hold (Effect.dollars n)]
  let holding := fun n => [clause (applies ∧ hold) False (Effect.dollars n)]
  ⟨"US:535",[
    [clause valid False (.signedDollars (accumulated535 a x paid)),
     clause (¬valid) False (.review "Check prior year dates, organizational deductions and group allocation.")],
    [clause valid False (.signedDollars (adjusted535 a x))],
    accounting (accrued a),
    accounting x.withoutCorporateCeiling170,
    accounting (deniedVIII a),
    accounting a.nol172,
    loss (immediateLoss x),
    loss (min x.lossWithout535b7A (lossReduction x)),
    loss (nonrecaptured x.history),
    loss f.accumulatedAtPriorClose,
    loss (nonrecaptured x.history),
    loss (deductionsSince1984 x.history),
    loss (earlierReductions x.history),
    accounting (netGainDeduction g),
    accounting g.netCapitalGain,
    [clause applies False (.signedDollars (attributableTax g))],
    [clause applies False (.instruction "Difference in subtitle taxes before this surcharge.")],
    accounting g.subtitleTaxesExceptThisPart,
    accounting g.taxesRecomputedWithoutGains,
    loss x.currentNetLossCarriedAsShortTermNext,
    accounting x.capitalLoss1212AppliedOnRegularReturn,
    [clause (applies ∧ hold) False (.instruction "Use the holding or investment company capital rules.")],
    [clause (applies ∧ hold) False (.instruction "Disregard (5) and (7)(A).")],
    holding (holdingShortGain x),
    holding (max f.accumulatedAtPriorClose f.recomputedPriorSubchapterCEP),
    [clause (applies ∧ x.foreignTaxableECIGain.isSome) False (.instruction "Only taxable US effectively connected gains and losses.")],
    [clause valid False (.dollars (shareholderRelief x))],
    [clause applies hold (.dollars credit),clause applies hold (.dollars (reasonableRetention f paid))],
    [clause (applies ∧ ¬hold) f.principallyEnumeratedPersonalServices (.dollars (minimumCredit f))],
    [clause (applies ∧ ¬hold ∧ f.principallyEnumeratedPersonalServices) False (.dollars (minimumCredit f))],
    holding credit,
    accounting (priorForCredit f),
    [clause (applies ∧ f.groupAllocation1561.isSome) False (.dollars (f.groupAllocation1561.getD 0))],
    [clause threshold False (.instruction "At least ten percent of foreign payer E&P."),
     clause (¬sourceSettled s) False (.review "Reconcile E&P amounts and the overlap between US sources and ECI under §535(d).")],
    [clause (threshold ∧ sourcedUS s) False (.dollars s.fromUSSources)],
    [clause (threshold ∧ connectedUS s) False (.dollars s.effectivelyConnected)],
    [clause (threshold ∧ s.recipientUSOwnedForeign904h6) False (.dollars s.receivedOutOfEPOrAsInterestThroughAnyEntities)],
    [clause s.recipientUSOwnedForeign904h6 False (.instruction "Recipient within §904(h)(6).")]]⟩

def adjustedReturn : BaseAdjustments := ⟨91160,19144,0,0,0,0,0,0⟩
def accumulation : AccumulatedItems :=
  ⟨0,⟨false,false,none,260000,12000,63000,14000,0⟩,[],
     ⟨0,19144,19144⟩,none,0,0,0,0,0,0,0,false,0,⟨0,0,0,false,0⟩⟩
theorem prior_payment_restores_floor :
    minimumCredit accumulation.credit = 2000 ∧
    minimumCredit {accumulation.credit with postYearDividendAssignedToPriorBy563a := 0} = 0 ∧
    earningsCredit accumulation.credit 30000 9000 = 5000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
