import TaxLaw.PortfolioIncome
namespace TaxLaw.ProtectedLaw
open Lean
open Lender
set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000
theorem post_equals_excess :
 fundAmounts 9999=some (9000,5400,13455,5390,18845) ∧
 fundAmounts 10000=some (9000,0,13455,5892,19347) := by decide +kernel
def LenderClass (x : Loan) : Prop :=
 x.kind=.insuredBank ∨ x.kind=.regulatedInsurer ∨
 (x.whollyOwnedDomesticOrganizedAndPrincipalPlace ∧
   (x.kind=.domesticBankHoldingSubsidiary ∨ x.kind=.domesticInsuranceHoldingSubsidiary)) ∨
 (x.kind=.farmerMac ∧ x.useAtAccrual=.substantiallyAgricultural)
def PropertyMatch (x : Loan) : Prop :=
 x.issue.valid ∧ x.issue.stamp≥20250705 ∧ x.atAccrualSecuredInStateOrPossession ∧
 ¬x.specifiedForeignBorrower ∧ x.useAtAccrual≠.other
theorem collateral_and_lender (x : Loan) :
 applies x=true ↔ PropertyMatch x ∧ LenderClass x := by
 cases e : x.kind <;> simp [PropertyMatch,LenderClass,applies,lender,e] <;> grind
def percentage139L (x : Loan) :=
 if applies x && resolved x then some (Lender.allocation x) else none
theorem par_amount (x : Loan) (v : Lender.Allocation) :
 percentage139L x=some v ↔
 (PropertyMatch x ∧ LenderClass x) ∧ x.principal>0 ∧ x.oldDebtRefinanced≤x.principal ∧
 (x.oldDebtRefinanced=0 ∨ x.oldDebtRefinanced=x.principal ∨ backed x=x.principal) ∧
 v.qualifiedPrincipal=min (x.principal-x.oldDebtRefinanced) (backed x) ∧
 v.excludeNumerator=x.interestReceived*v.qualifiedPrincipal ∧
 v.denominator=x.principal*4 ∧ v.section265PerHundredOnQualified=25 := by
 rw [←collateral_and_lender]
 cases v
 cases a : applies x <;> simp [percentage139L,allocation,Lender.qualified,resolved,a] <;> grind

-- Amounts under §265(a)(2),(b)(4)(B),(b)(6)(A)(ii)
-- on the QUALIFIED portion, in quarter-dollar units.
-- The extra (a) in the printed citation must be resolved first.
structure Attributable265 where
 qualifiedPortion : Bool
 carryingInterest : Nat
 basis : Nat
 debtAmount : Nat
 crossReferenceB6AiiConfirmed : Bool
 deriving Repr,ToJson,FromJson
def quarterPortions (x : Attributable265) :=
 if x.qualifiedPortion then
   some (x.carryingInterest,x.basis,if x.crossReferenceB6AiiConfirmed then some x.debtAmount else none,(4:Nat)) else none
theorem wholly_exempt_test_partial_amounts (x : Attributable265) (v : Nat × Nat × Option Nat × Nat) :
 quarterPortions x=some v ↔ x.qualifiedPortion ∧ v.2.2.2=4 ∧ v.1=x.carryingInterest ∧
  v.2.1=x.basis ∧ (if x.crossReferenceB6AiiConfirmed then v.2.2.1=some x.debtAmount else v.2.2.1=none) := by
 simp [quarterPortions];grind
end TaxLaw.ProtectedLaw
