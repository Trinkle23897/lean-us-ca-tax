import TaxLaw.JobInsurance
namespace TaxLaw.ReceiptsLaw
open Lean
open TaxCode.Individual Benefits
-- All inputs are whole dollars. The 85% rate applies also to a
-- half-dollar. A fortieth of a dollar suffices for exact arithmetic.
structure BenefitTax where
  filing : Filing
  apartAllYear : Bool
  agiWithout86_85c_135_137_221_911_931_933 : Int
  taxFreeInterest : Nat
  paid : Receipts
  deriving Repr,ToJson,FromJson
def modified (p : BenefitTax) := p.agiWithout86_85c_135_137_221_911_931_933+p.taxFreeInterest
def limits (x : BenefitTax) : Int × Int :=
   if x.filing = .mfj then (32000,44000) else
   if x.filing = .mfs && !x.apartAllYear then (0,0) else (25000,34000)
def ordinary (x : BenefitTax) :=
   A.taxableSS40 (A.baseAmount x.filing x.apartAllYear) (A.adjustedBaseAmount x.filing x.apartAllYear)
    (net x.paid) (modified x)
def Brackets (x : BenefitTax) (n : Int) : Prop :=
   let b : Int := max 0 ((received x.paid:Int)-x.paid.repaid)
   let (low,high) := limits x
   let twice := 2*modified x+b
   (twice ≤ 2*low ∧ n = 0) ∨
   (2*low < twice ∧ twice ≤ 2*high ∧ n = min (10*(twice-2*low)) (20*b)) ∨
   (twice > 2*high ∧ n = min (34*b) (17*(twice-2*high)+20*min b (high-low)))
theorem limits_from_filing (x : BenefitTax) :
  limits x = (A.baseAmount x.filing x.apartAllYear, A.adjustedBaseAmount x.filing x.apartAllYear) := by
  cases f : x.filing <;> cases a : x.apartAllYear <;>
    simp [limits,A.baseAmount,A.adjustedBaseAmount,f,a]
theorem provisional_income (x : BenefitTax) (n : Int) :
   some (ordinary x) = some n ↔ Brackets x n := by
   have := A.base_le_adjusted x.filing x.apartAllYear
   unfold Brackets ordinary
   rw [limits_from_filing]
   have after : max 0 ((received x.paid:Int)-x.paid.repaid) = (net x.paid:Int) := by unfold net;omega
   simp only [Option.some.injEq,A.taxableSS40,after]
   split <;> (try split) <;> omega

structure Repayment where
  paid : Receipts
  returnedFromThisYear : Nat
  otherwiseAllowable165 : Nat
  deriving Repr,ToJson,FromJson
def amountsPaid (x : Repayment) :=
   -- The hypothetical §165 amount here concerns earlier years.
   if x.returnedFromThisYear > received x.paid ||
      x.otherwiseAllowable165 + x.returnedFromThisYear > x.paid.repaid then none
   else some (net x.paid,x.otherwiseAllowable165 - (received x.paid - x.returnedFromThisYear))
theorem repayment_ceiling (x : Repayment) (v : Nat × Nat) :
  amountsPaid x = some v ↔
    let g := x.paid.monthlyTitleII+x.paid.tierOneEquivalent+x.paid.reductionReplacedByWC
    x.returnedFromThisYear ≤ g ∧ x.otherwiseAllowable165 + x.returnedFromThisYear ≤ x.paid.repaid ∧
    v.1+min g x.paid.repaid = g ∧
    v.2+min (g-x.returnedFromThisYear) x.otherwiseAllowable165 = x.otherwiseAllowable165 ∧ (v.1 = 0 ∨ v.2 = 0) := by
  cases v;simp [amountsPaid,net,received];omega
def gaveBack (current : Nat) : Repayment := ⟨⟨4000,0,0,6600⟩,current,3600⟩
def meetsBase (other : Int) : BenefitTax :=
   ⟨.single,false,other,0,⟨12000,1500,500,2000⟩⟩
end TaxLaw.ReceiptsLaw
