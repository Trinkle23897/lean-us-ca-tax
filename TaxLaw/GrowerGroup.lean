import TaxLaw.FarmCases
import TaxLaw.Affiliated
namespace TaxLaw.Growers
open Lean
open Elections Markets

-- §1504(a) without the insurance and RIC/REIT exclusions. Stock
-- under §1504(a)(4) must already be removed from both denominators.
def canCount (expanded insurance801 regulatedOrREIT otherExclusion : Bool) :=
  !otherExclusion && (expanded || (!insurance801 && !regulatedOrREIT))
def majority (x : Holding) := x.votes.majority && x.value.majority

theorem changed_affiliation (x : Holding) (i r : Bool) :
    canCount true i r false ∧ !canCount true i r true ∧
    (affiliatedShares x → majority x) ∧
    (2*x.votes.owned = x.votes.total ∨ 2*x.value.owned = x.value.total → majority x = false) := by
  simp [canCount,affiliatedShares,eighty,majority,Fraction.majority,Fraction.valid]; grind

def treatOne (capital profit : Fraction) (heldAtAllTimesBySameEAG : Bool) :=
  heldAtAllTimesBySameEAG && capital.valid && profit.valid &&
    capital.owned == capital.total && profit.owned == profit.total

theorem partnership (capital profit : Fraction) (allYear : Bool) :
    treatOne capital profit allYear ↔ allYear ∧ capital.total > 0 ∧ profit.total > 0 ∧
      capital.owned = capital.total ∧ profit.owned = profit.total := by
  simp [treatOne,Fraction.valid]; grind

-- EAG of specified cooperatives on the same calendar tax year.
-- Only patronage sources. Already reflect permitted losses and
-- intercompany adjustments. Keep signed QPAI for the GROUP cap.
structure Member where
  taxable : Int
  productionNet : Int
  qualifiedWages : Nat
  deriving Repr, FromJson, ToJson

def weight (m : Member) := m.productionNet.toNat
def earningsSum (vs : List Member) := (vs.map Member.taxable).sum
def netSum (vs : List Member) := (vs.map Member.productionNet).sum
def payments (vs : List Member) := (vs.map Member.qualifiedWages).sum
def weightSum (vs : List Member) := (vs.map weight).sum
def totalDPAD (vs : List Member) :=
  QBI.reduction (min (earningsSum vs).toNat (netSum vs).toNat) (payments vs)

theorem group_losses (vs : List Member) :
    (netSum vs).toNat ≤ weightSum vs ∧
    (totalDPAD vs > 0 → 0 < weightSum vs ∧ 0 < earningsSum vs ∧ 0 < netSum vs) := by
  have w : (netSum vs).toNat ≤ weightSum vs := by
    induction vs with
    | nil => simp [netSum,weightSum]
    | cons m ms ih =>
      change (m.productionNet + netSum ms).toNat ≤ m.productionNet.toNat+weightSum ms
      omega
  refine ⟨w,?_⟩
  simp only [totalDPAD,QBI.reduction]; omega

-- Exact pro rata entitlements. Negative production income has zero
-- weight. Do not impose an individual taxable-income or wages cap.
-- Keeping a common denominator avoids creating pennies by rounding.
structure Part where
  allowanceNumerator : Nat
  afterNumerator : Int
  increaseInLossNumerator : Nat
  deriving Repr, DecidableEq, ToJson

def distributeShare (divisor amount : Nat) (member : Member) :=
  let a := weight member * amount
  let i := member.taxable * (divisor:Int)
  let after := i-a
  Part.mk a after ((-after).toNat - (-i).toNat)

theorem member_loss_allowed (m : Member) (k award : Nat) :
    let p := distributeShare k award m
    (m.productionNet ≤ 0 → p.allowanceNumerator = 0) ∧
    p.increaseInLossNumerator = p.allowanceNumerator - (m.taxable*k).toNat := by
  simp only [distributeShare,weight]
  constructor
  · intro h; rw [show m.productionNet.toNat = 0 by omega]; simp
  · omega

private theorem pieces (vs : List Member) (divisor n : Nat) :
    ((vs.map (distributeShare divisor n)).map Part.allowanceNumerator).sum = weightSum vs*n := by
  induction vs with
  | nil => simp [weightSum]
  | cons m rest ih =>
    change weight m*n + ((rest.map (distributeShare divisor n)).map Part.allowanceNumerator).sum = (weight m + weightSum rest)*n
    rw [ih,Nat.add_mul]

def denominator (vs : List Member) := max (weightSum vs) 1
def portions (vs : List Member) := vs.map (distributeShare (denominator vs) (totalDPAD vs))

theorem exact_group_deduction (vs : List Member) :
    0 < denominator vs ∧
      ((portions vs).map Part.allowanceNumerator).sum = denominator vs * totalDPAD vs := by
  have w := group_losses vs
  simp only [portions,pieces,denominator]
  by_cases z : totalDPAD vs = 0
  · rw [z]; omega
  · rw [Nat.max_eq_left (show weightSum vs ≥ 1 by omega)]; omega
end TaxLaw.Growers
