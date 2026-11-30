import TaxLaw.RecoveryAndLeaseCosts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure BlackLungPayment where
  trust501c21 : Bool
  cashOrPermittedInvestment : Bool
  paidDuringYear : Bool
  onAccountByExtendedFilingDeadline : Bool
  amount : Nat
  deriving Repr, ToJson, FromJson

def currentMinerPayment (r : BlackLungPayment) :=
  if r.trust501c21 && r.cashOrPermittedInvestment &&
      (r.paidDuringYear || r.onAccountByExtendedFilingDeadline) then r.amount else 0

/-- Actuarial values for all trusts. Trust-specific carry must be
    attributed to that trust again in the following period. -/
structure MineFunding where
  payments : List BlackLungPayment
  carryInsEligible : Nat
  averageRemainingWorkingMonths : Nat
  differentMonths : Nat
  byRegulation : Bool
  proposedAndApproved : Bool
  computedUsingMonths : Nat
  levelFundingEmployeeLiability : Nat
  deficitsForAmountsPayableThisYear : List Nat
  reasonableConsistentActuarialBasis : Bool
  expectedPaymentsOnly : Bool
  pneumoconiosisDisabilityOrDeathFederalPartCOrState : Bool
  obligationAlsoClaimedByEmployerOrPredecessor162 : Bool
  deriving Repr, ToJson, FromJson

def ordinaryMiningMonths (m : MineFunding) := max 120 m.averageRemainingWorkingMonths
def otherMiningTerm (m : MineFunding) := m.byRegulation || m.proposedAndApproved
def miningTerm (m : MineFunding) :=
  if otherMiningTerm m then m.differentMonths else ordinaryMiningMonths m
def miningCap (m : MineFunding) :=
  max m.levelFundingEmployeeLiability m.deficitsForAmountsPayableThisYear.sum
def miningInputs (m : MineFunding) := m.carryInsEligible+(m.payments.map currentMinerPayment).sum

theorem funding_balance (m : MineFunding) :
    min (miningInputs m) (miningCap m) + (miningInputs m - miningCap m) = miningInputs m ∧
    (¬otherMiningTerm m → 120 ≤ miningTerm m) := by
  constructor
  · omega
  · intro h
    simp [miningTerm,ordinaryMiningMonths,h]
    omega

def mineFundingRows (m : MineFunding) : List EstimateLine :=
  let check := m.computedUsingMonths == miningTerm m && miningTerm m > 0 &&
    m.reasonableConsistentActuarialBasis && m.expectedPaymentsOnly &&
    m.pneumoconiosisDisabilityOrDeathFederalPartCOrState
  let deemed := m.payments.filter fun p => !p.paidDuringYear && p.onAccountByExtendedFilingDeadline
  let bad := m.payments.any fun p => p.trust501c21 && !p.cashOrPermittedInvestment
  [baseLine check (min (miningCap m) (miningInputs m)) ++ missingEstimate (!check)
     "Verify the actuarial basis, covered obligations, level funding and period.",
   baseLine check (miningCap m),baseLine check m.levelFundingEmployeeLiability,
   baseLine check m.deficitsForAmountsPayableThisYear.sum,
   taxLine m.reasonableConsistentActuarialBasis "Use the approved actuarial assumptions.",
   numbers (!otherMiningTerm m) (ordinaryMiningMonths m),
   numbers true m.averageRemainingWorkingMonths,numbers true 120,
   taxLine true "Count current miners under the Black Lung Benefits Act definition.",
   taxLine (otherMiningTerm m) "Substitute the specified period.",
   numbers m.byRegulation m.differentMonths,numbers m.proposedAndApproved m.differentMonths,
   numbers (otherMiningTerm m) (miningTerm m),
   taxLine m.expectedPaymentsOnly "Only trust-paid claims enter this calculation.",
   baseLine true (deemed.map currentMinerPayment).sum,
   taxLine bad "Disallow the ineligible in-kind contribution.",
   taxLine m.obligationAlsoClaimedByEmployerOrPredecessor162 "Disallow the overlapping §162(a) expense.",
   baseLine check (miningInputs m-miningCap m) ++
     taxLine (check && miningInputs m > miningCap m) "Carry each excess to its own trust next year.",
   taxLine m.pneumoconiosisDisabilityOrDeathFederalPartCOrState "Covered black lung benefit claim."]

structure WithdrawalContribution where
  byEmployerInto501c22 : Bool
  satisfies4223h : Bool
  contribution : Nat
  specifiedPeriod : Bool
  spansYears : Bool
  regulationShareNumerator : Nat
  regulationShareDenominator : Nat
  allocationVerified : Bool
  deriving Repr, ToJson, FromJson

def withdrawalRows (x : WithdrawalContribution) : List EstimateLine :=
  let proper := x.byEmployerInto501c22 && x.satisfies4223h
  let d := x.regulationShareDenominator
  let n := x.regulationShareNumerator
  let verified := x.allocationVerified && 0 < d && n ≤ d && (x.spansYears || n == 0 || n == d)
  let entitled := proper && x.specifiedPeriod
  let amount := shareLine (entitled && verified) (x.contribution*n) d
  [amount ++ missingEstimate (entitled && !verified) "Verify the share allocated for this tax year.",
   baseLine proper x.contribution,amount,
   taxLine (entitled && x.spansYears) "Prorate over the specified taxable years under regulations.",
   taxLine (proper && !x.specifiedPeriod) "Disallow an unrestricted-period contribution."]

end TaxLaw.IncomeDeductionsLaw
