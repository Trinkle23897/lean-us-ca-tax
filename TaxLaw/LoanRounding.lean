import TaxCode.Individual.A.Adjustments

namespace TaxLaw.LoanRounding
open TaxCode.Individual

/-- §221(b) with the unreduced precision of the ratio. For a whole-dollar
    Schedule 1, line 21, round the deduction once, after the phaseout.
    The phaseout band is positive for every eligible filing status. -/
def amount (interest lower band magi : Int) : Int :=
  let capped := max 0 (min interest A.studentLoanCap)
  let reduction := min band (max 0 (magi - lower))
  roundDollar (capped * (band - reduction)) band

def forHousehold (h : Household) (magi : Int) : Int :=
  if h.canBeClaimedAsDependent then 0
  else match A.studentLoanPhase h.filing with
    | none => 0
    | some (start, width) => amount h.studentLoanInterest start width magi

theorem decreasing (interest start band : Int) (ok : 0 < band)
    {m m' : Int} (hm : m ≤ m') :
    amount interest start band m' ≤ amount interest start band m := by
  apply A.roundDollar_mono ok
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem household_decreasing (h : Household) {m m' : Int} (hm : m ≤ m') :
    forHousehold h m' ≤ forHousehold h m := by
  unfold forHousehold
  split
  · omega
  · cases hf : h.filing <;> simp only [A.studentLoanPhase] <;>
      first | exact Int.le_refl _ | exact decreasing _ _ _ (by decide) hm

end TaxLaw.LoanRounding
