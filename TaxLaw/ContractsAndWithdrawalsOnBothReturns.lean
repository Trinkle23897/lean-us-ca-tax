import TaxLaw.RailPaymentsAndBeneficiaryTerms
import TaxLaw.EmployeeInvestmentAndProtection
import TaxLaw.HomeAndDisasterWithdrawals

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure PensionQuestions where
  periodic : Option LifeOrTermPayment := none
  ordinary : Option PolicyProceeds := none
  contributions : Option EmployeeInvestment := none
  borrowing : Option ParticipantBorrowing := none
  ownership : Option PolicyOwner := none
  railroad : Option RailCost := none
  survivor : Option SurvivorTerms := none
  early : Option EarlyPlanReceipt := none
  interruptedHome : Option UncompletedHomePurchase := none
  overseas : Option ForeignPensionCost := none
  deriving Repr, ToJson, FromJson

def ordinaryRailEmployee : RailCost :=
  ⟨.employee,false,false,false,1984,⟨1984,6,8⟩,30000,0,0,0⟩

def exemptPensionWhileAbroad : ForeignPensionCost :=
  ⟨true,40000,16000,true,true,true,7500,true,true⟩

def contractAndPlanRows (q : PensionQuestions) :=
  let owner := q.ownership.getD (businessNonPlanAnnuity false)
  let w := q.early.getD (earlyCoverageAtYearEnd 30 true)
  List.flatten [
    whenPlanApplies q.periodic.isSome (periodicPaymentRules (q.periodic.getD (retirementAtSeventyFive 59))),
    whenPlanApplies q.ordinary.isSome (policyReceiptRows (q.ordinary.getD (smallBurialPledge 25000))),
    whenPlanApplies q.contributions.isSome (employeeInvestmentRules (q.contributions.getD {})),
    whenPlanApplies q.borrowing.isSome (planBorrowingRules (q.borrowing.getD (disasterLoan72 0))),
    whenPlanApplies q.ownership.isSome (annuityPenaltyRows owner),
    whenPlanApplies q.railroad.isSome (railPensionRows (q.railroad.getD ordinaryRailEmployee)),
    whenPlanApplies q.survivor.isSome (survivorPaymentRows (q.survivor.getD (beneficiaryAnniversary 4))),
    whenPlanApplies q.early.isSome (earlyExemptionRows w),
    whenPlanApplies q.early.isSome (changedOrRepayableRows w q.interruptedHome),
    retirementDisasterRows w,
    whenPlanApplies q.ownership.isSome (imputedIncomeAndMecRows owner),
    whenPlanApplies q.overseas.isSome (foreignCostRows (q.overseas.getD exemptPensionWhileAbroad))]

def contractsAtRetirement : PensionQuestions :=
  {periodic := some (retirementAtSeventyFive 60), survivor := some (beneficiaryAnniversary 5),
   ownership := some (businessNonPlanAnnuity false), overseas := some exemptPensionWhileAbroad,
   railroad := some ordinaryRailEmployee, contributions := some (returningMissionary 4500)}

def severalPlanEvents : PensionQuestions :=
  {early := some (recoveryAfterDisaster 2), borrowing := some (disasterLoan72 2),
   ordinary := some (smallBurialPledge 25001)}

inductive PairedReceipt
  | pension (q : LifeOrTermPayment)
  | early (q : EarlyPlanReceipt)
  | rider (contract : PolicyProceeds) (californiaTreatsChargeAsPayment : Bool) (early : ReceiptsLaw.EarlyContract)
  deriving Repr, ToJson, FromJson

/-- Amounts prior to any authorized income spread. Tax additions in thousandths of a dollar. -/
structure PaymentOnBothReturns where
  federalIncluded : Nat
  stateIncluded : Nat
  federalAdditionMills : Nat
  stateAdditionMills : Nat
  remainingStateBasisExcess : Nat
  deriving Repr, ToJson, DecidableEq

def pairedPlanReceipt : PairedReceipt → Option PaymentOnBothReturns
  | .pension q => do
    let included := Pension.receipts q.terms - (← periodicExclusion72 q)
    let state := Pension.recover included q.additionalStateBasis
    guard (q.terms.ageAtStart ≥ 60)
    return ⟨included,state.included,0,0,state.balance⟩
  | .early q => do
    guard (q.change.isNone && q.returned.isNone && q.transferredPortionOfGovernment457.isNone)
    let federal ← earlyReceiptTax false q
    let state ← earlyReceiptTax true q
    return ⟨federal.taxable,state.taxable,federal.additionalInMills,state.additionalInMills,
      q.payment.caBasisRemaining-federal.taxable⟩
  | .rider q caPayment p => do
    guard (q.event == .qualifyingRiderCharge && caPayment && (q.kind == .mec || q.kind == .annuity))
    let us ← contractAllocation q
    let ca ← contractAllocation {q with event := .payment}
    let taxed := {p with taxable := ca.included, mec7702AInsteadOfAnnuity := q.kind == .mec}
    return ⟨us.included,ca.included,0,ReceiptsLaw.addition72 true taxed,
      ca.endingInvestment-us.endingInvestment⟩

def bothReceiptLaws (k : String) (q : PairedReceipt) : Option (Resolution PaymentOnBothReturns) := do
  guard (["US:72","17085"].contains k)
  let out ← pairedPlanReceipt q
  return .onlyWhen true out out

theorem bothReceiptLaws_cases (k : String) (q : PairedReceipt) (y : PaymentOnBothReturns) :
    resolve (bothReceiptLaws k) q = some y ↔ permits (bothReceiptLaws k) q y :=
  prescribed_effect _ _ _

def riderOnModifiedEndowment : PairedReceipt :=
  .rider {smallBurialPledge 25001 with event := .qualifyingRiderCharge, amount := 1100}
    true (ReceiptsLaw.endowment true)

def simpleInFirstYear : PairedReceipt :=
  .early {payment := ⟨.simple ⟨2024,11,1⟩,⟨1986,4,20⟩,⟨2025,6,18⟩,9000,600,.ordinary⟩}

theorem special_simple_rates_use_each_states_tax_base :
    pairedPlanReceipt simpleInFirstYear = some ⟨9000,8400,2250000,504000,0⟩ ∧
    pairedPlanReceipt (.pension (retirementAtSeventyFive 60)) = some ⟨9000,7800,0,0,0⟩ ∧
    pairedPlanReceipt riderOnModifiedEndowment = some ⟨0,1100,0,27500,1100⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
