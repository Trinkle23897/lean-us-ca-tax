import TaxLaw.NaturalGasLimits
namespace TaxLaw.BondLaw
open Lean
structure TimeToUse where
 reasonableUntilNeeded : Bool
 months : Nat
 mortgageOrVeteran : Bool
 loansToTwoOrMore : Bool
 loanResaleOrRepaymentForRelending : Bool
 constructionPortionOnly : Bool
 deriving Repr,FromJson,ToJson
def capMonths (x : TimeToUse) :=
 if x.loanResaleOrRepaymentForRelending then 3 else if x.constructionPortionOnly then 24 else 6
def interim (x : TimeToUse) :=
 x.reasonableUntilNeeded &&
 (x.mortgageOrVeteran || !x.loansToTwoOrMore || x.months≤capMonths x)
theorem temporary_periods (x : TimeToUse) (v : Bool) :
 some (interim x)=some v ↔ (v ↔
 x.reasonableUntilNeeded ∧ (¬x.mortgageOrVeteran → x.loansToTwoOrMore →
 x.months≤24 ∧ (x.loanResaleOrRepaymentForRelending→x.months≤3) ∧ (¬x.constructionPortionOnly→x.months≤6))) := by
 simp [interim,capMonths,ExclusionLaw.sameAnswer v];grind
structure Proceeds where
 proceedsBeforeAdditions : Nat
 receiptsFromInvestmentIncludingPrincipal : Nat
 additionsForDebtService : Nat
 contraryTreatmentBySecretary : Nat
 acquiredInvestmentPropertyUsingGrossProceeds : Bool
 carriesOutGovernmentPurpose : Bool
 studentNoteReceiptsAtIssuePriceYield : Nat
 education438PaymentsIncluded : Nat
 regulationOverridesEducationRule : Bool
 deriving Repr,FromJson,ToJson
def nonpurpose (x : Proceeds) :=
 let total:=x.proceedsBeforeAdditions+x.receiptsFromInvestmentIncludingPrincipal+x.additionsForDebtService
 (total-x.contraryTreatmentBySecretary,x.acquiredInvestmentPropertyUsingGrossProceeds && !x.carriesOutGovernmentPurpose,
   x.studentNoteReceiptsAtIssuePriceYield - (if x.regulationOverridesEducationRule then 0 else x.education438PaymentsIncluded))
theorem separate_nonpurpose (x : Proceeds) (v : Nat × Bool × Nat) :
 some (nonpurpose x)=some v ↔
 let gross:=x.receiptsFromInvestmentIncludingPrincipal+x.proceedsBeforeAdditions+x.additionsForDebtService
 v.1+min gross x.contraryTreatmentBySecretary=gross ∧
 (v.2.1 ↔ ¬x.carriesOutGovernmentPurpose ∧ x.acquiredInvestmentPropertyUsingGrossProceeds) ∧
 (if x.regulationOverridesEducationRule then v.2.2=x.studentNoteReceiptsAtIssuePriceYield
  else v.2.2=x.studentNoteReceiptsAtIssuePriceYield-x.education438PaymentsIncluded) := by
 rcases v with ⟨a,b,c⟩;simp [nonpurpose,ExclusionLaw.sameAnswer b];grind
structure FundYear where
 bonaFideDebtService : Bool
 grossEarnings : Nat
 fixedAllTerms : Bool
 anyPrivateActivity : Bool
 averageMaturityMonths : Nat
 qualifiedConstructionSpendingComplete : Bool
 interest : Int
 gainLoss : Int
 deriving Repr,FromJson,ToJson
def ignoredDebtFund (x : FundYear) :=
 x.bonaFideDebtService && (x.grossEarnings<100000 ||
 (!x.anyPrivateActivity && x.fixedAllTerms && x.averageMaturityMonths≥60) ||
 x.qualifiedConstructionSpendingComplete)
def nonPurposeEarnings (x : FundYear) := if ignoredDebtFund x then 0 else x.interest+x.gainLoss
theorem gain_and_loss (x : FundYear) (v : Int) :
 some (nonPurposeEarnings x)=some v ↔
 if x.bonaFideDebtService ∧ (x.grossEarnings<100000 ∨ x.qualifiedConstructionSpendingComplete ∨
   (x.averageMaturityMonths≥60 ∧ x.fixedAllTerms ∧ ¬x.anyPrivateActivity))
 then v=0 else v-x.gainLoss=x.interest := by
 simp [nonPurposeEarnings,ignoredDebtFund];grind
-- Inputs already on the same valuation date under §1.148-3.
-- The rebate sum is excluded. The payment cannot be deducted.
def rebates (x : Int × Int × Nat) : Nat × Nat := ((x.1-x.2.1).toNat+x.2.2,0)
theorem amount_and_no_deduction (x : Int × Int × Nat) (v : Nat × Nat) :
 some (rebates x)=some v ↔ (v.1:Int)=max 0 (x.1-x.2.1)+x.2.2 ∧ v.2=0 := by
 rcases v with ⟨a,b⟩;simp [rebates];omega
end TaxLaw.BondLaw
