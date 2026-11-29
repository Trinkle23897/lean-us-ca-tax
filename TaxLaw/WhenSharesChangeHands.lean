import TaxLaw.ExerciseToClosing
namespace TaxLaw.MinimumLaw
open Lean
open EmployeeStock (TransferKind disposedCount approvedTransfer)
deriving instance DecidableEq for TransferKind

inductive StockKind where
  | incentive | purchase
  deriving Repr, DecidableEq, ToJson, FromJson

structure TransferFacts where
  source : StockKind
  kind : TransferKind
  stock : Nat
  employeeKeepsOnTermination : Nat
  tenderedForIncentiveOptionBeforeHoldingPeriod : Bool
  insolventOwnerInQualifyingProceeding : Bool
  transferredToFiduciaryOrForCreditorsInThatProceeding : Bool
  deriving Repr, ToJson, FromJson

def insolvency (x : TransferFacts) :=
  x.source == .incentive && x.insolventOwnerInQualifyingProceeding &&
  x.transferredToFiduciaryOrForCreditorsInThatProceeding

structure TransferEffect where
  under424 : Nat
  forHoldingPeriod : Nat
  continuesWithSpouse : Bool
  deriving Repr, ToJson, DecidableEq

/-- Section 422(c)(3) affects the holding-period test. The spouse
    transfer rule carries over treatment under Part II. -/
def sharesDisposed (x : TransferFacts) : Option TransferEffect :=
  if x.employeeKeepsOnTermination > x.stock then none
  else
    let n := disposedCount x.kind x.stock x.employeeKeepsOnTermination
                           x.tenderedForIncentiveOptionBeforeHoldingPeriod
    some ⟨n, if insolvency x then 0 else n, x.kind == .spouse1041⟩

def TransfersByKind (x : TransferFacts) (v : TransferEffect) :=
  x.employeeKeepsOnTermination ≤ x.stock ∧
  (if x.kind = .saleExchangeGiftOrTitle ∨
      (x.kind = .specifiedExchange ∧ x.tenderedForIncentiveOptionBeforeHoldingPeriod)
   then v.under424 = x.stock
   else if x.kind = .jointEnded then v.under424 + x.employeeKeepsOnTermination = x.stock
   else v.under424 = 0) ∧
  (if x.source = .incentive ∧ x.insolventOwnerInQualifyingProceeding ∧
      x.transferredToFiduciaryOrForCreditorsInThatProceeding
   then v.forHoldingPeriod = 0 else v.forHoldingPeriod = v.under424) ∧
  (v.continuesWithSpouse ↔ x.kind = .spouse1041)

theorem exception_scope (x : TransferFacts) (v : TransferEffect) :
    sharesDisposed x = some v ↔ TransfersByKind x v := by
  cases v
  cases hk : x.kind <;>
    simp [sharesDisposed, TransfersByKind, disposedCount, insolvency, hk, and_assoc] <;> grind

inductive EmployeeEffect where
  | stockTransfer (incomeWhenTransferred deduction162 amountToCorporations : Nat)
  | dispositionYear (calendarYear : Nat) (withhold24 : Bool)
  deriving Repr, DecidableEq, ToJson

structure HoldTest where
  otherConditionsMet : Bool
  holdingPeriodsMet : Bool
  exercisingHolderEligible1043 : Bool
  pursuantToCertificate1043 : Bool
  calendarDispositionYear : Nat
  paid : Nat
  deriving Repr, ToJson, FromJson

def transferTerms (x : HoldTest) : Option EmployeeEffect :=
  if !x.otherConditionsMet then none
  else if approvedTransfer true x.holdingPeriodsMet
           (x.exercisingHolderEligible1043 && x.pursuantToCertificate1043) then
    some (.stockTransfer 0 0 x.paid)
  else some (.dispositionYear x.calendarDispositionYear false)

def Treatment (x : HoldTest) (v : EmployeeEffect) :=
  x.otherConditionsMet ∧
  if x.holdingPeriodsMet ∨ (x.exercisingHolderEligible1043 ∧ x.pursuantToCertificate1043)
  then v = .stockTransfer 0 0 x.paid
  else v = .dispositionYear x.calendarDispositionYear false

theorem divestiture_and_disposition_year (x : HoldTest) (v : EmployeeEffect) :
    transferTerms x = some v ↔ Treatment x v := by
  simp [transferTerms, Treatment, approvedTransfer]
  grind

def inBankruptcy (iso : Bool) : TransferFacts :=
  ⟨if iso then .incentive else .purchase, .saleExchangeGiftOrTitle, 120, 0, false, true, true⟩

def specialSale (eligible : Bool) : HoldTest := ⟨true,false,eligible,true,2025,8500⟩
end TaxLaw.MinimumLaw
