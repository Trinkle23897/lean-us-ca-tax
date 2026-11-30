import TaxLaw.ExemptionComponents
import TaxLaw.RelatedPerson
import TaxLaw.EarningsNotices

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open ReleaseRefund (SettlementPayment settlementTax)

/-- The non-named route looks to the identity of the original
plaintiff. Sharing a home under §152(d)(2)(H) alone is insufficient. -/
structure SettlementBeneficiary where
  taxYearStarts : Date
  taxYearEnds : Date
  recipientTaxpayer : Bool
  fundsReceived : Date
  namedDOJFundOrSuccessor : Bool
  civilActionProceeds : Bool
  governmentDefendant : Bool
  plaintiffIsRecipient : Bool
  presidentPastOrPresent : Bool
  spouseOfPresident : Bool
  kinOfPresident : OrdinaryBase.Link
  controlledByOneOrMoreUnder52b : Bool
  payment : Nat
  includedBefore22000 : Nat
  allOtherTaxAfterExclusionCents : Nat
  originalDue : Date
  deriving Repr, ToJson, FromJson

namespace SettlementBeneficiary
def family (x : SettlementBeneficiary) :=
  x.spouseOfPresident || OrdinaryBase.bloodQR x.kinOfPresident>0
def specified (x : SettlementBeneficiary) :=
  x.presidentPastOrPresent || x.family || x.controlledByOneOrMoreUnder52b
def otherRoute (x : SettlementBeneficiary) :=
  x.civilActionProceeds && x.governmentDefendant && x.specified && !x.plaintiffIsRecipient
def covered (x : SettlementBeneficiary) :=
  x.recipientTaxpayer && x.taxYearStarts.valid && x.taxYearEnds.valid && x.fundsReceived.valid &&
  x.taxYearStarts.stamp≤x.fundsReceived.stamp && x.fundsReceived.stamp≤x.taxYearEnds.stamp &&
  settlementTax ⟨x.taxYearStarts.year,x.namedDOJFundOrSuccessor,x.otherRoute,x.payment⟩
def tax (x : SettlementBeneficiary) := if x.covered then x.payment else 0
def reduction (x : SettlementBeneficiary) := min x.includedBefore22000 x.tax
def total (x : SettlementBeneficiary) := 100*x.tax+x.allOtherTaxAfterExclusionCents
def rows (x : SettlementBeneficiary) : List EstimateLine :=
  let t := metTest
  let a := x.covered
  let r := taxLine a
  [baseLine true x.tax,numbers a 22000,t x.family,t x.spouseOfPresident,t (OrdinaryBase.bloodQR x.kinOfPresident>0),
   t (x.namedDOJFundOrSuccessor || x.otherRoute),t x.namedDOJFundOrSuccessor,t x.otherRoute,t x.specified,
   t x.presidentPastOrPresent,t x.family,t x.controlledByOneOrMoreUnder52b,t x.recipientTaxpayer,
   r "Apply the part's incorporated definitions.",baseLine a x.reduction,r "No ordinary credit or deduction against the added tax.",
   installmentLine true x.total,quarterDate (a && x.originalDue.valid) x.originalDue,r "Use FTB's prescribed form and manner.",
   r "Apply Part 10.2 except Chapter 4 Articles 6 and 7.",taxLine true "FTB may prescribe regulations.",
   taxLine true "The specified APA procedures do not apply.",quarterDate true ⟨2030,12,1⟩]
end SettlementBeneficiary

def fundShare (y : Nat) (samePerson : Bool) : SettlementBeneficiary :=
  ⟨⟨y,1,1⟩,⟨y,12,31⟩,true,⟨y,10,13⟩,false,true,true,samePerson,false,false,
   .parent,false,25000,12000,70000,⟨y+1,4,15⟩⟩
theorem named_fund_independent :
    (fundShare 2025 false).tax=0 ∧ (fundShare 2026 false).tax=25000 ∧
    (fundShare 2026 false).reduction=12000 ∧ (fundShare 2029 true).tax=0 ∧
    ({fundShare 2029 true with namedDOJFundOrSuccessor:=true} : SettlementBeneficiary).tax=25000 ∧
    (fundShare 2030 false).tax=0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
