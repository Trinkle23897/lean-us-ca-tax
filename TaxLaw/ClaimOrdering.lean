import TaxLaw.CareFromCustody
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual (Filing)
-- Net tax after exempt amounts is the base of §17054.5. These are
-- the only two below-line nonrefundable credits in this case.
structure Capacity where
  afterExemption : Nat
  tentativeMinimum : Nat
  care : Nat
  custody : Nat
  deriving Repr,ToJson,FromJson
structure Ordered where
  service : Nat
  family : Nat
  remaining : Nat
  deriving Repr,DecidableEq,ToJson
def orderNonref (q : Capacity) : Ordered :=
  let above := min q.care (q.afterExemption-q.tentativeMinimum)
  let below := min q.custody (q.afterExemption-above)
  ⟨above,below,q.afterExemption-above-below⟩
def CreditLimits (x : Capacity) (u : Ordered) : Prop :=
 u.service + u.family + u.remaining = x.afterExemption ∧
 u.service ≤ x.care ∧ u.family ≤ x.custody ∧
 (u.service = 0 ∨ u.service + x.tentativeMinimum ≤ x.afterExemption) ∧
 (u.service = x.care ∨ u.service + x.tentativeMinimum ≥ x.afterExemption) ∧
 (u.family = x.custody ∨ u.remaining = 0)
theorem shall_exhaust_in_order (x : Capacity) (p : Ordered) :
    some (orderNonref x) = some p ↔ CreditLimits x p := by
  cases p
  simp [orderNonref,CreditLimits]
  omega
def validPriority (x : Capacity) := California.creditsUsed {} x.care x.custody
                   x.afterExemption x.tentativeMinimum 0
theorem credit_limit_540 (x : Capacity) :
    let a := orderNonref x
    let c := validPriority x
    c.aboveTMT = a.service ∧ c.belowTMT = a.family ∧ c.left = a.remaining := by
   simp only [orderNonref,validPriority,California.creditsUsed,California.aboveMinimum,
     List.map_nil,List.sum_nil,California.pos]
   omega

def billedTax (ca : Bool) (x : FamilyYear) (b : Bool) : Schedule :=
  let f := fileAs x.family b
  ⟨f,((income x b:Int) - basic ca f).toNat⟩
def federal16 (x : FamilyYear) (b : Bool) := ordinaryUS (billedTax false x b)
def california31 (x : FamilyYear) (b : Bool) :=
   let u := billedTax true x b
   California.regularTax u.filing u.taxable
def california35 (x : FamilyYear) (b : Bool) :=
   (california31 x b - exemption (exemptFor x.family b (income x b))).toNat
def homeAt (x : FamilyYear) (b : Bool) := legalHome x.family b (california35 x b)
def bothCare (ca : Bool) (x : FamilyYear) (b : Bool) :=
    calculated ca (listedCosts x b) (PersonalCredit.allowedCost ca (listedCosts x b))
def caFamily (x : FamilyYear) (b : Bool) :=
  let c := homeAt x b
  California.familyCredit c.filing c.line35 (choice c)
def roomCA (x : FamilyYear) (b : Bool) : Capacity :=
  ⟨california35 x b,(California.tentative (fileAs x.family b) (income x b) none).toNat,
   (bothCare true x b).toNat,(caFamily x b).toNat⟩
def separateWork (x : FamilyYear) (b : Bool) := workFor x.family b (wages x b) (income x b)
def separateCA (x : FamilyYear) (b : Bool) := stateFor x.family b (wages x b) (income x b)
def careUsed (x : FamilyYear) (b : Bool) := TaxCode.Individual.D.used (federal16 x b) (bothCare false x b)
def childFor (x : FamilyYear) (b : Bool) : Children :=
  let r := assignedRoles x.family b
  -- Social security amounts do not enter the one-child method.
  ⟨fileAs x.family b,r.for24.toNat,r.forODC.toNat,income x b,federal16 x b - careUsed x b,
    wages x b,0,(workAmount (separateWork x b)).toNat,false⟩
theorem exactly_one (x : FamilyYear) :
   let a := childFor x true
   let b := childFor x false
   a.qualifyingCTC+a.qualifyingODC+b.qualifyingCTC+b.qualifyingODC = 1 := by
   have h := (no_conflicting_roles x.family).2.1
   simp only [childFor,assignedRoles,entitled24]
   grind [Bool.toNat]
end TaxLaw.ParentLaw
