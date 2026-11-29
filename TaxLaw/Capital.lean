import TaxCode.Forms.ScheduleD
import TaxCode.Individual.C.AMT
import TaxLaw.Options

namespace TaxLaw.Capital
open TaxCode.Individual TaxCode.Individual.C TaxCode.Forms.ScheduleD Lean

structure Gains where
  short : Int := 0
  long : Int := 0
  deriving DecidableEq, Repr, ToJson, FromJson

def lossLimit (f : Filing) : Int := if f == .mfs then 1500 else 3000

def Gains.taxed (g : Gains) (f : Filing) := max (-lossLimit f) (g.short + g.long)

def Gains.ncg (g : Gains) := max 0 (g.long + min 0 g.short)

theorem loss_floor (g : Gains) (f : Filing) :
    g.taxed f ≥ -lossLimit f ∧
    (g.taxed f = g.short + g.long ↔ -lossLimit f ≤ g.short + g.long) := by
  unfold Gains.taxed; omega

theorem smaller_gain (g : Gains) :
    g.ncg = max 0 (min g.long (g.short + g.long)) := by unfold Gains.ncg; omega

/-- §1212(b), Schedule D capital loss carryover worksheet. The first argument
    from line 1 is before the taxable income zero floor. Positive loss balances. -/
def Gains.carry (g : Gains) (f : Filing) (line1 : Int) : Gains :=
  let deduction := max 0 (-(g.taxed f))
  let used := min deduction (max 0 (line1 + deduction))
  let sh := max 0 (-g.short)
  ⟨max 0 (sh - used - max 0 g.long), max 0 (-g.long - max 0 g.short - max 0 (used-sh))⟩

theorem loss_accounting (g : Gains) (f : Filing) (beforeFloor : Int) :
    let c := g.carry f beforeFloor
    let deducted := max 0 (-(g.taxed f))
    c.short + c.long + min deducted (max 0 (beforeFloor + deducted)) =
      max 0 (-(g.short + g.long)) := by
  have ok : lossLimit f ≥ 0 := by unfold lossLimit; split <;> omega
  simp only [Gains.carry, Gains.taxed]; omega

structure SalesTotal where
  compensation : Int := 0
  amtCompensation : Int := 0
  regular : Gains
  alternative : Gains
  deriving ToJson, Repr

def accumulate (r : SalesTotal) (d : ISO.Disposed) : SalesTotal :=
  let add := fun (g : Gains) (a : Int) =>
    if d.longTerm then {g with long := g.long + a} else {g with short := g.short + a}
  ⟨r.compensation + d.wages, r.amtCompensation + d.amtWages,
    add r.regular d.gain, add r.alternative d.amtGain⟩

def total (base : Gains) (ds : List ISO.Disposed) :=
  ds.foldl accumulate ⟨0, 0, base, base⟩

def adjustment (f : Filing) (s : SalesTotal) :=
  s.amtCompensation - s.compensation + s.alternative.taxed f - s.regular.taxed f

theorem separate_loss_limits (s : SalesTotal) (f : Filing) :
    s.compensation + s.regular.taxed f + adjustment f s =
    s.amtCompensation + s.alternative.taxed f := by unfold adjustment; omega

/-- §1(h), 2025, including unrecaptured §1250 and 28-percent gain. Follows
    the tax-table and whole-dollar line convention of the other worksheets. -/
def regular (i : Inputs) : Int :=
  if i.r28 = 0 ∧ i.u1250 = 0 then regularTax i.filing i.ti (w10 i)
  else min (line16Tax i.filing i.ti)
    (line16Tax i.filing (w21 i) + roundDollar (15*w30 i) 100 +
     roundDollar (20*w33 i) 100 + roundDollar (25*w39 i) 100 + roundDollar (28*w42 i) 100)

theorem rate_ceiling (i : Inputs) : regular i ≤ line16Tax i.filing i.ti := by
  unfold regular; split
  · exact regularTax_le _ _ _
  · omega

/-- 6251 Part III lines 12–40. Sixteenths of a dollar. Regular worksheet
    supplies the occupied brackets even when AMT basis gives a different gain. -/
structure Bands where
  ordinary : Int
  zero : Int
  fifteen : Int
  twenty : Int
  twentyFive : Int
  deriving Repr, ToJson

def allocate (te l13 l15 room0 room15 : Int) : Bands :=
  let all := min te l15
  let pref := min te l13
  let zero := min pref (max 0 room0)
  let fifteen := min (pref - zero) (max 0 room15)
  ⟨te - all, zero, fifteen, pref - zero - fifteen, all - pref⟩

theorem amt_partition (te pref all z m : Int) (ht : 0 ≤ te) (hp : 0 ≤ pref) (ha : pref ≤ all) :
    let b := allocate te pref all z m
    b.ordinary + b.zero + b.fifteen + b.twenty + b.twentyFive = te ∧
    0 ≤ b.ordinary ∧ 0 ≤ b.zero ∧ 0 ≤ b.fifteen ∧ 0 ≤ b.twenty ∧ 0 ≤ b.twentyFive := by
  simp only [allocate]; omega

def bands (te : Int) (reg alt : Inputs) : Bands :=
  let l13 := w13 alt
  let l15 := min (w10 alt) (l13 + alt.u1250)
  let l21 := max 0 (maxZeroRate reg.filing - w14 reg)
  let l29 := max 0 (max15Rate reg.filing - l21 - w21 reg)
  allocate te (16 * l13) (16 * l15) (16 * l21) (16 * l29)

def tentativeQ (te : Int) (reg alt : Inputs) : Int :=
  let b := bands te reg alt
  min (rate2628 reg.filing te)
    (rate2628 reg.filing b.ordinary + 15*b.fifteen + 20*b.twenty + 25*b.twentyFive)

theorem tentative_bounded (te : Int) (reg alt : Inputs) :
    tentativeQ te reg alt ≤ rate2628 reg.filing te := by simp only [tentativeQ]; omega

def addedTax (tmt aftc reg repayment ftc : Int) : Int :=
  max 0 (max 0 (tmt - aftc) - max 0 (reg + repayment - ftc))

theorem amt_due_iff (tmt aftc reg repayment ftc : Int) :
    0 < addedTax tmt aftc reg repayment ftc ↔ tmt - aftc > max 0 (reg + repayment - ftc) := by
  unfold addedTax; omega

def minimumCredit (available regularLessCredits netTMT : Int) : Int :=
  min (max 0 available) (max 0 (regularLessCredits - netTMT))

theorem credit_floor (available left tmt : Int) (ha : 0 ≤ available) :
    let k := minimumCredit available left tmt
    0 ≤ k ∧ k ≤ available ∧ left - k ≥ min left tmt ∧ (left ≤ tmt → k = 0) := by
  unfold minimumCredit; omega

end TaxLaw.Capital
