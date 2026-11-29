import TaxLaw.ChangedProductionUse
import TaxLaw.UsefulLife
namespace TaxLaw.ExpenseLaw
open Lean
open California (Date)

structure AlaskaPipe where
  alaskaGasSystemOrAppurtenance : Bool
  gasProcessingPlant : Bool
  dailyBTU : Nat
  service : Date
  elect2014 : Bool
  deriving Repr, ToJson, FromJson

def pipelineYears (x : AlaskaPipe) : Option Nat :=
 if x.alaskaGasSystemOrAppurtenance && !x.gasProcessingPlant &&
     x.dailyBTU>500000000000 && x.service.valid &&
     (x.service.stamp≥20140101 || x.elect2014) then some 7 else none

def IncludedSystem (x : AlaskaPipe) :=
  x.alaskaGasSystemOrAppurtenance ∧ ¬x.gasProcessingPlant ∧
  x.dailyBTU>500000000000 ∧ x.service.valid ∧
   (x.service.stamp≥20140101 ∨ (x.service.stamp<20140101 ∧ x.elect2014))

theorem capacity_and_start (x : AlaskaPipe) (v : Nat) :
    pipelineYears x=some v ↔ IncludedSystem x ∧ v=7 := by
  simp [pipelineYears,IncludedSystem];grind

/-- §168(i)(14). One item, all periods (including renewals
    and extensions) in chronological order, amounts in cents.
    Ordinary dealer status includes regular customer contracts
    and substantial early returns of the property. -/
structure LeaseOption where
 heldForTheseContractsByOrdinaryDealer : Bool
 tangiblePersonalTypicallyHomeUse : Bool
 individualCustomer : Bool
 titledAsOwnershipOption : Bool
 dealerKeepsTitleUntilPaidOrEarlyPurchase : Bool
 specifiesStartAndMaximum : Bool
 weeklyInsteadOfMonthly : Bool
 regularPayments : List Nat
 aggregateGenerallyExceedsRetailAndInterest : Bool
 endOfPeriodRightToReturnInOrderFreeOfFurtherObligationWithoutRefund : Bool
 noDispositionByCustomerBeforePaid : Bool
 deriving Repr, ToJson, FromJson

def paymentTerms (w : Bool) (xs : List Nat) :=
  !xs.isEmpty && xs.length≤(if w then 156 else 36) && xs.sum≤1000000 &&
    decide (xs.Pairwise fun a b => a≥b ∧ 5*b≥2*a)

def optionYears (ca : Bool) (x : LeaseOption) :=
  if x.heldForTheseContractsByOrdinaryDealer && x.tangiblePersonalTypicallyHomeUse &&
    x.individualCustomer && x.titledAsOwnershipOption &&
    x.dealerKeepsTitleUntilPaidOrEarlyPurchase && x.specifiesStartAndMaximum &&
    paymentTerms x.weeklyInsteadOfMonthly x.regularPayments &&
    x.aggregateGenerallyExceedsRetailAndInterest &&
    x.endOfPeriodRightToReturnInOrderFreeOfFurtherObligationWithoutRefund &&
    x.noDispositionByCustomerBeforePaid then some (if ca then 4 else 3) else none

def ConsumerAgreement (x : LeaseOption) :=
  x.heldForTheseContractsByOrdinaryDealer ∧ x.tangiblePersonalTypicallyHomeUse ∧
  x.individualCustomer ∧ x.titledAsOwnershipOption ∧
  x.dealerKeepsTitleUntilPaidOrEarlyPurchase ∧ x.specifiesStartAndMaximum ∧
  x.regularPayments≠[] ∧ x.regularPayments.sum≤1000000 ∧
  (x.weeklyInsteadOfMonthly → x.regularPayments.length≤156) ∧
  (¬x.weeklyInsteadOfMonthly → x.regularPayments.length≤36) ∧
  x.regularPayments.Pairwise (fun a b => a≥b ∧ 5*b≥2*a) ∧
  x.aggregateGenerallyExceedsRetailAndInterest ∧
  x.endOfPeriodRightToReturnInOrderFreeOfFurtherObligationWithoutRefund ∧
  x.noDispositionByCustomerBeforePaid

theorem qualified_option (ca : Bool) (x : LeaseOption) (v : Nat) :
    optionYears ca x=some v ↔ ConsumerAgreement x ∧ v=(if ca then 4 else 3) := by
  simp [optionYears,ConsumerAgreement,paymentTerms];grind

theorem different_lives_same_contract (x : LeaseOption) :
   optionYears false x=some 3 ↔ optionYears true x=some 4 := by simp [qualified_option]

def pipeSize (extra : Nat) : AlaskaPipe :=
  ⟨true,false,500000000000+extra,⟨2013,12,31⟩,true⟩

def ownLastPayment (cents : Nat) : LeaseOption :=
  ⟨true,true,true,true,true,true,false,[50000,30000,cents],true,true,true⟩

theorem decreasing_to_forty_percent :
     optionYears true (ownLastPayment 20000)=some 4 ∧
     optionYears true (ownLastPayment 19999)=none := by decide +kernel
end TaxLaw.ExpenseLaw
