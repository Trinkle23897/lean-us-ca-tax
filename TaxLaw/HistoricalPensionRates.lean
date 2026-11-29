import TaxLaw.OlderWorkerElection
import TaxLaw.StateIncome
namespace TaxLaw.RetirementLaw
open Lean
open California (Band)
/-- The special schedules for lines 24 and 27 of 2025 Form 4972
    and lines 19 and 25 of G-1. Independent of present filing status.
    Lower in dollars, base in cents, marginal rate per thousand. -/
def historical (ca : Bool) : List Band :=
  if ca then
    [⟨27090,145090,110⟩,⟨24460,118790,100⟩,⟨21850,95300,90⟩,
      ⟨19220,74260,80⟩,⟨16630,56130,70⟩,⟨13980,40230,60⟩,
      ⟨11360,27130,50⟩,⟨8710,16530,40⟩,⟨6110,8730,30⟩,
      ⟨3490,3490,20⟩,⟨0,0,10⟩]
  else
    [⟨85790,3111600,500⟩,⟨57190,1738800,480⟩,⟨42300,1113420,420⟩,
      ⟨34320,810180,380⟩,⟨28600,615700,340⟩,⟨22880,444100,300⟩,
      ⟨17160,295380,260⟩,⟨13710,216030,230⟩,⟨11440,170630,200⟩,
      ⟨9170,129770,180⟩,⟨6690,90090,160⟩,⟨4530,57690,150⟩,⟨2270,26050,140⟩,
      ⟨1190,13090,120⟩,⟨0,0,110⟩]

/-- Annual base in $0.0001. Divide by 10 inside the marginal schedule.
    The result in units of $0.0000001 includes multiplication by 10. -/
def tenTax (ca : Bool) (n : Nat) := (Taxable.marginal 100000 (historical ca) n).toNat

def printedRate (rows : List Band) (x : Int) : Int :=
  match rows with
  | [] => 0
  | b::bs =>
    if b.lower*100000 < x then b.base*1000000 + b.rate*(x-b.lower*100000)
    else printedRate bs x

def basesCorrect : List Band → Bool
  | [] => true
  | b::bs =>
    b.lower ≥ 0 && b.rate ≥ 0 && b.base ≥ 0 &&
    bs.all (fun a => a.lower < b.lower && a.rate ≤ b.rate) &&
    b.base*1000000 == Taxable.marginal 100000 bs (100000*b.lower) && basesCorrect bs

theorem all_historical_bases (ca : Bool) : basesCorrect (historical ca) := by
  cases ca <;> decide +kernel

private theorem applyBand (rows : List Band) (x : Int) (ok : basesCorrect rows) :
    Taxable.marginal 100000 rows x = printedRate rows x ∧ 0 ≤ printedRate rows x := by
  induction rows with
  | nil => exact ⟨rfl,by simp [printedRate]⟩
  | cons b bs ih =>
    simp only [basesCorrect,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨_,hr⟩,hb⟩,_⟩,base⟩,rest⟩ := ok
    simp only [Taxable.marginal,printedRate]
    split
    · have delta : 0 ≤ x-100000*b.lower := by omega
      have inc := Int.mul_nonneg delta hr
      rw [Int.min_eq_left (by omega),Int.max_eq_right delta,←base]
      rw [Int.mul_comm b.lower,Int.mul_comm b.rate]
      omega
    · rw [Int.min_eq_right (by omega),Int.max_eq_left (by omega)]
      simpa using ih rest

theorem all_incomes_use_printed_row (ca : Bool) (x : Nat) :
    (tenTax ca x : Int) = printedRate (historical ca) x := by
  obtain ⟨eq,lo⟩ := applyBand (historical ca) x (all_historical_bases ca)
  simp [tenTax,eq]; omega

/-- Amount before the annuity offset on a whole-dollar adjusted
    base specified after the allowance and any estate deduction. -/
def scaledRate (ca : Bool) (x : Nat) := (tenTax ca (x*10000)+5000000)/10000000

theorem read_pension_schedule (ca : Bool) (x v : Nat) :
    some (scaledRate ca x) = some v ↔
      let exact := printedRate (historical ca) (x*10000)
      (v:Int)*10000000-5000000 ≤ exact ∧ exact < (v:Int)*10000000+5000000 := by
  have h := all_incomes_use_printed_row ca (x*10000)
  simp only [Option.some.injEq,scaledRate] at *
  rw [Int.natCast_mul] at h
  change _ = printedRate (historical ca) ((x:Int)*10000) at h
  omega
end TaxLaw.RetirementLaw
