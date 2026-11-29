import TaxLaw.BondAndGrants
namespace TaxLaw.ExclusionLaw
open Lean
open Education TaxCode.Individual
structure AnnualBond where
  aggregateSameQualifiedClass : Bond
  status : Filing
  modifiedIncome : Int
  deriving Repr,ToJson,FromJson

def validBond (b : Bond) :=
 b.birth.valid && b.issue.valid && b.issue.day==1 && (ISO.afterMonths b.birth 288).valid &&
 b.issue.year≤2025 && b.birth.stamp<b.issue.stamp && b.proceeds>0 && b.unreportedInterest≤b.proceeds
def interestForSchool (x : AnnualBond) :=
 let b:=x.aggregateSameQualifiedClass
 if validBond b then some (exclude b x.status x.modifiedIncome) else none
def EarnedOnBonds (b : Bond) (f : Filing) (m : Int) (v : Nat) : Prop :=
 let lower:=if f=.mfj then 149250 else 99500
 let spread:=if f=.mfj then 30000 else 15000
 let net:=b.tuitionFeesOrEligibleDeposits-b.taxFreeAssistance-b.forCreditsOr529Or530
 let d:=b.proceeds*spread
 validBond b ∧
 (if f≠.mfs ∧ b.seriesEEorIAndPermittedOwner ∧ b.issue.year≥1990 ∧
     (ISO.afterMonths b.birth 288).stamp < b.issue.stamp then
   v=min b.unreportedInterest
    ((2*(b.unreportedInterest*min b.proceeds net*(spread-(m.toNat-lower)))+d)/(2*d))
  else v=0)
theorem two_ratios (x : AnnualBond) (v : Nat) :
 interestForSchool x=some v ↔ EarnedOnBonds x.aggregateSameQualifiedClass x.status x.modifiedIncome v := by
 have h := fun b : Bond => show validBond b → b.proceeds≠0 by simp [validBond];grind
 cases x with
 | mk b f m =>
   cases f <;> simp [interestForSchool,EarnedOnBonds,Education.exclude,Education.eligible,percentage,costs,bounds] <;> grind

-- Ratio supplied externally using the §1(f)(3) reference year.
-- Rounding to the nearest 50, halfway moves to the next 50.
structure BondIndex where
  joint : Bool
  after1990 : Bool
  increaseSince1989 : Nat
  denominator : Nat
  deriving Repr,ToJson,FromJson
def educationStart (x : BondIndex) : Option Nat :=
 let b:=if x.joint then 60000 else 40000
 if x.denominator=0 then none else
 some (b+if x.after1990 then 50*((b*x.increaseSince1989+25*x.denominator)/(50*x.denominator)) else 0)
theorem threshold_rounded (x : BondIndex) (v : Nat) :
 educationStart x=some v ↔ 0<x.denominator ∧
 let b:=if x.joint then 60000 else 40000
 if x.after1990 then v=b+50*((b*x.increaseSince1989+25*x.denominator)/(50*x.denominator))
 else v=b := by simp [educationStart];grind
def annuityBond : AnnualBond := ⟨(couple 164250).paid,.mfj,164250⟩
end TaxLaw.ExclusionLaw
