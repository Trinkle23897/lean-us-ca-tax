import TaxLaw.CareBenefitsAndLimits
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (CarePeriod LimitedCare)
structure Window where
 days : Nat
 qualifiedCosts : Nat
 reimbursementsToCount : Nat
 periodicInsured : Nat
 periodicSecond : Nat
 periodicThird : Nat
 terminal101g : Nat
 verifiedSameInsuredProRataAgreesWithAnnualShares : Bool
 deriving Repr,ToJson,FromJson
def onePeriod (p : Window) : CarePeriod :=
 ⟨p.days,p.qualifiedCosts,p.reimbursementsToCount,p.periodicInsured,
 p.periodicSecond+p.periodicThird,p.terminal101g,p.verifiedSameInsuredProRataAgreesWithAnnualShares⟩
structure SplitLimit where
 aggregate : LimitedCare
 line25Insured : Nat
 line25Second : Nat
 line25Third : Nat
 line26Insured : Nat
 line26Second : Nat
 line26Third : Nat
 deriving Repr,DecidableEq,ToJson
def part25 (p : Window) (k : Nat) : Nat :=
 let n:=p.periodicSecond+p.periodicThird
 (2*p.periodicSecond*k+n)/(2*n)
def recipientRows (p : Window) (s : LimitedCare) : SplitLimit :=
 let l:=s.limitAfterReimbursement
 let i:=if p.periodicSecond+p.periodicThird=0 then l else min p.periodicInsured l
 let a:=part25 p (l-i)
 let b:=l-i-a
 ⟨s,i,a,b,p.periodicInsured-i,p.periodicSecond-a,p.periodicThird-b⟩
/-- In whole dollars the last return takes the balance. Where a
    half-dollar tie would call for a rounding allocation, leave the
    decision for review. No deduction or credit inferred here. -/
def ties (p : Window) (l : Nat) :=
 let n:=p.periodicSecond+p.periodicThird
 n>0 && 2*(p.periodicSecond*(l-p.periodicInsured)%n)==n
def balances (v : SplitLimit) :=
 v.line25Insured+v.line25Second+v.line25Third==v.aggregate.limitAfterReimbursement &&
 v.line26Insured==v.aggregate.taxableInsured && v.line26Second+v.line26Third==v.aggregate.taxableOthers
def allocateCare (p : Window) : Option SplitLimit := do
 let s ← taxes8853 (onePeriod p)
 let r:=recipientRows p s
 if !ties p s.limitAfterReimbursement && balances r then some r else none
def SplitCorrect (p : Window) (v : SplitLimit) :=
 let l:=v.aggregate.limitAfterReimbursement
 Statement (onePeriod p) v.aggregate ∧ ¬ties p l ∧
 v.line25Insured=(if p.periodicSecond+p.periodicThird=0 then l else min p.periodicInsured l) ∧
 v.line25Second=part25 p (l-v.line25Insured) ∧
 v.line25Insured+v.line25Second+v.line25Third=l ∧
 v.line26Insured=p.periodicInsured-v.line25Insured ∧ v.line26Insured=v.aggregate.taxableInsured ∧
 v.line26Second=p.periodicSecond-v.line25Second ∧ v.line26Third=p.periodicThird-v.line25Third ∧
 v.line26Second+v.line26Third=v.aggregate.taxableOthers
theorem all_returns_accounted_for (p : Window) (v : SplitLimit) :
 allocateCare p=some v ↔ SplitCorrect p v := by
 cases k:taxes8853 (onePeriod p) <;> simp [allocateCare,SplitCorrect,←one_insured_same_period,k]
 rename_i s
 have spec (v : SplitLimit) : recipientRows p s=v ↔ v.aggregate=s ∧
    v.line25Insured=(if p.periodicSecond+p.periodicThird=0 then s.limitAfterReimbursement
                     else min p.periodicInsured s.limitAfterReimbursement) ∧
    v.line25Second=part25 p (s.limitAfterReimbursement-v.line25Insured) ∧
    v.line25Third=s.limitAfterReimbursement-v.line25Insured-v.line25Second ∧
    v.line26Insured=p.periodicInsured-v.line25Insured ∧
    v.line26Second=p.periodicSecond-v.line25Second ∧ v.line26Third=p.periodicThird-v.line25Third := by
    cases v;unfold recipientRows;grind
 have eq:= (spec _).mp rfl
 rw [spec]
 simp [balances] at *
 grind
end TaxLaw.DefinitionLaw
