import TaxLaw.MarketEntries
import TaxLaw.ShippingTaxes

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive RemitFunding where
  | cash | moneyOrder | cashierCheck | designatedInstrument
  | eligibleAccount | usDebit | usCredit | otherNonphysical
  deriving Repr, BEq, ToJson, FromJson
structure RemittanceAmount where
  date : California.Date
  qualifiedUnderEFTA : Bool
  funds : RemitFunding
  dollarsTransferred : Nat
  collectedCents : Nat := 0
  multiParty : Bool := false
  deriving Repr, ToJson, FromJson

def physicalTransfer (x : RemittanceAmount) :=
  [RemitFunding.cash,.moneyOrder,.cashierCheck,.designatedInstrument].contains x.funds
def exceptRemit (x : RemittanceAmount) :=
  [RemitFunding.eligibleAccount,.usDebit,.usCredit].contains x.funds
def taxableTransfer (x : RemittanceAmount) :=
  x.qualifiedUnderEFTA && SpecialExcise.subjectRemittance x.date (physicalTransfer x) (exceptRemit x)
def remitTaxCents (x : RemittanceAmount) := if taxableTransfer x then x.dollarsTransferred else 0
structure RemittancePayable where
  senderTaxCents : Nat
  uncollectedProviderCents : Nat
  quarter : Nat
  deriving Repr, DecidableEq, ToJson
def collectRemittance (x : RemittanceAmount) : Option RemittancePayable := do
  guard x.date.valid
  let tax := remitTaxCents x
  return ⟨tax,tax-x.collectedCents,(x.date.month-1)/3+1⟩

def remittedFundsRows (x : RemittanceAmount) : TradeRows :=
  let a := remitTaxCents x
  let k := x.funds
  let period := x.date.valid && x.date.year ≥ 2026
  let q := period && x.qualifiedUnderEFTA

  List.flatten
    [[[ratioIf x.date.valid a 100],
      [ratioIf x.date.valid a 100],
      [countIf (q && taxableTransfer x) ((x.date.month-1)/3+1)],
      [ratioIf (q && taxableTransfer x) (a-x.collectedCents : Nat) 100],
      [valueIf (q && physicalTransfer x) x.dollarsTransferred],
      [valueIf (q && exceptRemit x) 0]],
     List.replicate 3 [valueIf (q && k == .eligibleAccount) 0],
     [[valueIf (q && (k == .usDebit || k == .usCredit)) 0],
      [traceIf q "EFTA-covered sender, transfer and provider"],
      [traceIf q "EFTA-covered sender, transfer and provider"],
      [valueIf (q && k == .usCredit) 0],
      [valueIf (q && k == .usDebit) 0],
      [traceIf (q && x.multiParty) "Financing transaction under 7701(l)"]]]

def examplePayment (year : Nat) : RemittanceAmount :=
  ⟨⟨year,1,1⟩,true,.moneyOrder,550,200,false⟩
theorem transfer_tax_begins_2026 :
    collectRemittance (examplePayment 2025) = some ⟨0,0,1⟩ ∧
    collectRemittance (examplePayment 2026) = some ⟨550,350,1⟩ ∧
    collectRemittance {examplePayment 2026 with funds := .usDebit} = some ⟨0,0,1⟩ :=
  by decide +kernel

def remittanceTaxCalcRule (k : String) (x : RemittanceAmount) : Option (Resolution RemittancePayable) := do
  guard (["US:4475"].contains k)
  let r ← collectRemittance x
  return .onlyWhen true r r

theorem remittanceTaxCalc_exact (k : String) (x : RemittanceAmount) (r : RemittancePayable) :
    resolve (remittanceTaxCalcRule k) x = some r ↔ permits (remittanceTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RemittanceIssue where
  | remittedFunds (facts : RemittanceAmount)
  deriving Repr, ToJson, FromJson

def remittanceTaxPlan : RemittanceIssue → Plan TradeEffect
  | .remittedFunds x => ⟨"US:4475",remittedFundsRows x⟩

abbrev remittanceTaxRule := readPlan remittanceTaxPlan
theorem remittanceTax_cases (k : String) (x : RemittanceIssue) (v : Judgments TradeEffect) :
    resolve (remittanceTaxRule k) x = some v ↔ permits (remittanceTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
