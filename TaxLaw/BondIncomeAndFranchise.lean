import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- Regular tax, direct obligations paid at par. State columns include
-- subdivisions. Federal and California exemptions establish the stated
-- categories independently. No debt-financing, OID or premium adjustment.
structure OrdinaryBonds where
  directTreasury : Nat
  californiaExemptOnIncomeReturn : Nat
  otherState : Nat
  taxableOther : Nat
  municipalExempt103 : Nat
  deriving Repr, FromJson, ToJson

def franchiseInterest (x : OrdinaryBonds) :=
  x.directTreasury + x.californiaExemptOnIncomeReturn + x.otherState + x.taxableOther
def incomeInterest (x : OrdinaryBonds) := x.otherState + x.taxableOther
def federalInterest (x : OrdinaryBonds) := franchiseInterest x - x.municipalExempt103
def bondCategories (x : OrdinaryBonds) :=
  x.municipalExempt103 ≤ x.californiaExemptOnIncomeReturn + x.otherState
  deriving Decidable

theorem bond_reconciliation (x : OrdinaryBonds) (ok : bondCategories x) :
    federalInterest x + x.municipalExempt103 = franchiseInterest x ∧
    incomeInterest x + x.directTreasury + x.californiaExemptOnIncomeReturn = franchiseInterest x := by
  simp only [franchiseInterest,federalInterest,incomeInterest,bondCategories] at *
  omega

inductive InterestByChapter where
  | bonds24272 (chapter2Measure : Bool) (x : OrdinaryBonds)
  deriving Repr, FromJson, ToJson
def interestByChapterPlan : InterestByChapter → Plan Effect
  | .bonds24272 b x => ⟨"24272",[amountIf b (franchiseInterest x) ++
      instructionIf b "Include the full government and other bond interest in gross income under Chapter 2." ++
      reviewIf (!decide (bondCategories x)) "Reconcile §103 separately for the federal return."]⟩
abbrev interestByChapterRule := readPlan interestByChapterPlan
theorem interestByChapter_cases (k : String) (q : InterestByChapter) (v : Judgments Effect) :
    resolve (interestByChapterRule k) q = some v ↔ permits (interestByChapterRule k) q v :=
  prescribed_effect _ _ _
def mixedBonds : OrdinaryBonds := ⟨15000,4000,3000,2000,7000⟩
theorem three_bond_bases :
    (federalInterest mixedBonds,franchiseInterest mixedBonds,incomeInterest mixedBonds) =
      (17000,24000,5000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
