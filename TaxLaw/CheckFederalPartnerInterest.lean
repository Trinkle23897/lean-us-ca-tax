import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalInterestBusinesses
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalPartnerInterest
open Lean StatutoryCheck

open CheckFederalEnergyCosts (Money cash cents)

-- One direct partner and one source partnership, after the 704(d)
-- ordering and multi-partner allocations. IDs are synthetic integers.
structure Share where
  partnership : Nat
  oldExcessExpenseWithReducedBasis : Nat
  previouslyNegativeNowWithBasis : Nat
  currentExcessExpense : Nat
  basisAvailableForNewExcessAfter704d : Nat
  currentExcessTaxableIncome : Nat
  currentExcessInterestIncome : Nat
  directPartnerLoanIncome : Nat
  newlyExemptUnderGrossReceipts : Bool
  deriving Repr, ToJson, FromJson

structure Amounts where
  partnership : Nat
  treatedAsExpense : Nat
  addATI : Nat
  addInterestIncome : Nat
  removeFromOtherLoanIncome : Nat
  newBasisReduction : Nat
  negativeExpense704d : Nat
  basisReducingExpenseStillSuspended : Nat
  deriving Repr, DecidableEq, ToJson

def owing (q : Share) := q.oldExcessExpenseWithReducedBasis+q.previouslyNegativeNowWithBasis
def charged (q : Share) := min q.currentExcessExpense q.basisAvailableForNewExcessAfter704d
def selfPaid (q : Share) := min q.currentExcessExpense q.directPartnerLoanIncome

def release (q : Share) :=
  let otherwise := if q.newlyExemptUnderGrossReceipts then owing q else
    Interest.released true (owing q) q.currentExcessTaxableIncome q.currentExcessInterestIncome
  otherwise + min (owing q+charged q-otherwise) (selfPaid q)

def amounts (q : Share) : Amounts :=
  ⟨q.partnership,release q,q.currentExcessTaxableIncome,q.currentExcessInterestIncome+selfPaid q,
    selfPaid q,charged q+q.previouslyNegativeNowWithBasis,
    q.currentExcessExpense-charged q,owing q+charged q-release q⟩

def claims (q : Share) : Amounts :=
  let suspended := q.currentExcessExpense-q.basisAvailableForNewExcessAfter704d
  let new := q.currentExcessExpense-suspended
  let owed := q.previouslyNegativeNowWithBasis+q.oldExcessExpenseWithReducedBasis
  let unpaid := if q.newlyExemptUnderGrossReceipts then 0 else
    owed-q.currentExcessInterestIncome-q.currentExcessTaxableIncome
  let stock := unpaid+new-selfPaid q
  ⟨q.partnership,owed+new-stock,q.currentExcessTaxableIncome,selfPaid q+q.currentExcessInterestIncome,
    selfPaid q,q.previouslyNegativeNowWithBasis+new,suspended,stock⟩

theorem separate_source_and_basis (q : Share) : amounts q = claims q := by
  simp only [amounts,claims,release,Interest.released,charged,owing]
  cases q.newlyExemptUnderGrossReceipts <;> simp <;> omega

def valid (x : Share) :=
  if x.newlyExemptUnderGrossReceipts then
    x.currentExcessExpense+x.currentExcessTaxableIncome+x.currentExcessInterestIncome == 0
  else x.currentExcessExpense == 0 || x.currentExcessTaxableIncome+x.currentExcessInterestIncome == 0

structure Transfer where
  amountAtTransfer : Share
  -- Covers taxable sales, transfers without recognition, and death.
  fractionOfTotalFmvTransferred : Nat × Nat
  disposedBasisJustBeforeIncrease : Nat
  prior704dNegativeStillSuspended : Nat
  deriving Repr, ToJson, FromJson

structure Settlement where
  adjustedBasisTransferred : Money
  ebieExtinguishedWithoutDeduction : Money
  retainedPositiveEBIE : Money
  retainedNegative704d : Money
  noDeductionEitherPartyForRestoredBasis : Bool
  deriving Repr, DecidableEq, ToJson

def increase (x : Transfer) (d : Amounts) : Settlement :=
  let a := x.fractionOfTotalFmvTransferred
  let debt := cents d.basisReducingExpenseStillSuspended
  let increase := debt*cents a.1/cents a.2
  let negative := cents (d.negativeExpense704d+x.prior704dNegativeStillSuspended)
  ⟨cash (cents x.disposedBasisJustBeforeIncrease+increase),cash increase,cash (debt-increase),
    cash (if a.1 = a.2 then 0 else negative),true⟩

def proportions (x : Transfer) :=
  let a := x.fractionOfTotalFmvTransferred
  valid x.amountAtTransfer && 0 < a.1 && a.1 ≤ a.2

def fmv := "核对转让份额与转让前持有份额的公允价值，以及分得本合伙的超额利息"
def run (x : Transfer) : Outcome Settlement :=
  if proportions x then .ordinary (increase x (amounts x.amountAtTransfer)) else .needs fmv

def law (x : Transfer) (y : Outcome Settlement) :=
  (proportions x = false ∧ y = .needs fmv) ∨
  (proportions x ∧ y = .ordinary (increase x (claims x.amountAtTransfer)))

theorem agrees (x : Transfer) (y : Outcome Settlement) : run x = y ↔ law x y := by
  simp only [run,law,separate_source_and_basis]
  grind

def first : Share := ⟨1,50000,0,0,0,5000,15000,0,false⟩

theorem disposition_and_newly_exempt :
    run ⟨first,(1,3),200000,0⟩ = .ordinary ⟨⟨210000,1⟩,⟨10000,1⟩,⟨20000,1⟩,⟨0,1⟩,true⟩ ∧
    release {first with
      currentExcessTaxableIncome := 0, currentExcessInterestIncome := 0,
      newlyExemptUnderGrossReceipts := true} = 50000 ∧
    amounts ⟨1,0,0,20000,10000,0,0,5000,false⟩ = ⟨1,5000,0,5000,5000,10000,10000,5000⟩ :=
    by decide +kernel

end TaxLaw.CheckFederalPartnerInterest
