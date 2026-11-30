import TaxLaw.NativeEarningsAndProfits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome
deriving instance Repr, ToJson, FromJson for Recipient

structure DecedentItem where
  recipient : Recipient
  excludedFromEarlierReturns : Bool
  collectedOrOtherConsideration : Nat
  transferFMV : Nat
  noteFace : Option Nat := none
  noteBasis453B : Nat := 0
  canceled : Bool := false
  cancellationAtDeath : Bool := false
  unenforceable : Bool := false
  transferredToObligor : Bool := false
  relatedObligor : Bool := false
  estatesSharePaidToBeneficiaries : Nat := 0
  qualifyingExpensesPaidByLiableRecipient : Nat := 0
  credit27 : Nat := 0
  estateLiable : Bool := false
  depletion : Nat := 0
  estateTaxAfterCredits : Nat
  taxWithoutNetIRD : Nat
  estateValueOfRetainedRight : Nat
  estateValueOfAllRights : Nat
  deductionsReducingNetValue : Nat := 0
  gstTaxOnPriorIncomeFromTerminationOrDirectSkip : Nat := 0
  jointAndSurvivorAfterStart : Bool := false
  survivorWithinLifeExpectancy : Bool := false
  survivorTaxableUnder72 : Nat := 0
  annuityAtDeath : Nat := 0
  expectedRecovery72 : Nat := 0
  annuityEstateValue : Nat := 0
  deceasedPartner : Bool := false
  deriving Repr, ToJson, FromJson

namespace DecedentItem
def cancelled (x : DecedentItem) :=
  x.noteFace.isSome && (x.canceled || x.unenforceable || x.cancellationAtDeath)
def deemedSale (x : DecedentItem) :=
  x.cancelled || (x.noteFace.isSome && x.transferredToObligor)
def sale (x : DecedentItem) := x.deemedSale || x.recipient== .transferSale
def value (x : DecedentItem) :=
  if x.deemedSale && x.relatedObligor then max (x.noteFace.getD 0) x.transferFMV else x.transferFMV
def income (x : DecedentItem) :=
  if !x.excludedFromEarlierReturns then 0
  else if x.sale then max x.collectedOrOtherConsideration x.value-(if x.noteFace.isSome then x.noteBasis453B else 0)
  else x.collectedOrOtherConsideration
def survivor (x : DecedentItem) := x.jointAndSurvivorAfterStart && x.survivorWithinLifeExpectancy
def taxDeduction (x : DecedentItem) :=
  let v := if x.survivor then x.survivorTaxableUnder72 else x.income
  let right : TrustIncome.Right :=
    ⟨true,.onDeath,v-x.estatesSharePaidToBeneficiaries,0,x.estateTaxAfterCredits-x.taxWithoutNetIRD,
      x.estateValueOfRetainedRight,x.estateValueOfAllRights⟩
  (incomeOfDecedent right).2.2

def lines (x : DecedentItem) : List EstimateLine :=
  let t := metTest
  let good := x.excludedFromEarlierReturns
  let paid := fun k => baseLine (good && x.recipient==k && !x.sale) x.income
  let debt := good && x.noteFace.isSome
  let value := x.annuityAtDeath-x.expectedRecovery72
  let annuity := fractionAtRow x.survivor (value*x.annuityEstateValue,x.annuityAtDeath)
  let expense := x.qualifyingExpensesPaidByLiableRecipient
  [baseLine good x.income,paid .estate,paid .onDeath,paid .distributee,baseLine (good && x.sale) x.income,
   taxLine good "Retain the decedent's character.",t debt,
   baseLine debt (x.noteFace.getD 0-x.noteBasis453B),baseLine (debt && x.sale) x.income,
   t debt,t (debt && x.transferredToObligor),t x.cancelled,t (debt && x.cancellationAtDeath),
   baseLine (x.deemedSale && x.relatedObligor) x.value,t (debt && x.unenforceable),
   baseLine true expense ++ baseLine true x.credit27,baseLine true expense,baseLine x.estateLiable expense,
   baseLine (!x.estateLiable) expense,baseLine true x.depletion,
   baseLine (good || x.survivor) x.taxDeduction,baseLine (good && x.estatesSharePaidToBeneficiaries>0)
     (x.income-x.estatesSharePaidToBeneficiaries),
   t good,baseLine good x.estateTaxAfterCredits,baseLine good (x.estateValueOfAllRights-x.deductionsReducingNetValue),
   baseLine good (x.estateTaxAfterCredits-x.taxWithoutNetIRD),baseLine true x.gstTaxOnPriorIncomeFromTerminationOrDirectSkip,
   baseLine good (x.income-x.taxDeduction),
   t x.survivor,t x.jointAndSurvivorAfterStart,t x.survivorWithinLifeExpectancy,
   baseLine x.survivor x.survivorTaxableUnder72,annuity,baseLine x.survivor value,annuity,
   t x.survivor,t x.survivorWithinLifeExpectancy,baseLine x.survivor x.expectedRecovery72,t x.deceasedPartner]
end DecedentItem

def cancelledByDeath (related : Bool) : DecedentItem :=
  {recipient:= .estate,excludedFromEarlierReturns:=true,collectedOrOtherConsideration:=0,transferFMV:=40000,
   noteFace:=some 100000,noteBasis453B:=30000,cancellationAtDeath:=true,relatedObligor:=related,
   estateTaxAfterCredits:=65000,taxWithoutNetIRD:=25000,estateValueOfRetainedRight:=70000,estateValueOfAllRights:=100000}

theorem related_note_floor_and_ird_deduction :
    (cancelledByDeath false).income=10000 ∧ (cancelledByDeath true).income=70000 ∧
    (cancelledByDeath true).taxDeduction=28000 ∧
    ({cancelledByDeath true with estatesSharePaidToBeneficiaries:=40000} : DecedentItem).taxDeduction=12000 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
