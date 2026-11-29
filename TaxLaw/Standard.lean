import TaxLaw.IndividualRules
namespace TaxLaw.Standard
open TaxCode.Individual Lean

-- Federal dependent worksheet line 2 also feeds California's
-- dependent worksheet. Additional amounts include taxable
-- scholarship income already in otherIncome, never wages twice.
def dependentAmount (h : Household) (otherEarned : Nat) :=
  max 1350 (h.wages+h.seIncome-A.halfSeTax h + otherEarned+450)

def basic (h : Household) (spouseDependent : Bool) (otherEarned : Nat) :=
  let ceiling := B.basicStandard h.filing
  if h.canBeClaimedAsDependent || spouseDependent then
    min ceiling (dependentAmount h otherEarned) else ceiling

def standard (h : Household) (b : B.Facts) (spouseDependent : Bool) (otherEarned : Nat) :=
  if h.filing = .mfs ∧ b.spouseItemizes = true then 0
  else basic h spouseDependent otherEarned + B.additionalStandard h b

theorem common_floor (h : Household) (spouse : Bool) (other : Nat)
    (d : h.canBeClaimedAsDependent || spouse) :
    basic h spouse other = min (B.basicStandard h.filing) (dependentAmount h other) ∧
    California.standard h spouse other = min (if California.narrow h.filing then 5706 else 11412)
      (dependentAmount h other) := by simp [basic,California.standard,d,dependentAmount]

theorem separate_limit (h : Household) (b : B.Facts) (dep : Bool) (e : Nat)
    (s : h.filing = .mfs) (it : b.spouseItemizes) : standard h b dep e = 0 := by
  simp [standard,s,it]

theorem matches_upstream (h : Household) (b : B.Facts) (se : A.halfSeTax h = 0) :
    standard h b false 0 = B.standardDeduction h b := by
  have common : basic h false 0 = B.basicStandardFor h := by
    unfold basic B.basicStandardFor
    simp [dependentAmount,se,B.earnedIncome,B.dependentFloor,B.dependentAddOn,Int.add_comm]
  simp only [standard,B.standardDeduction,common]

end TaxLaw.Standard
