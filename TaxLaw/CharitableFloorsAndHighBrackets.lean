import TaxLaw.SchoolsFundsAndPreservation
import TaxLaw.AdjustedExpense

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TaxCode.Individual (Filing)
open Charity (Groups)

/-- Rev. Proc. 2025-32, §3.01. Other years require their own rev. proc. -/
def highestBracket26 : Filing → Int
  | .single | .hoh => 640600
  | .mfj | .qss => 768700
  | .mfs => 384350

structure NetItemization where
  year : Nat
  filing : Filing
  individual : Bool
  taxableWithout68 : Int
  deductionsAfterOtherLimits : Nat
  deriving Repr,ToJson,FromJson

def finalItemTerms (x : NetItemization) : Definitions.Overall :=
  ⟨x.year,x.individual,x.taxableWithout68,x.deductionsAfterOtherLimits,highestBracket26 x.filing⟩

def reduced37ths (x : NetItemization) :=
  ReceiptsLaw.reductionNumerator (x.year≥2026) (finalItemTerms x)

def finalItemization (x : NetItemization) : List EstimateLine :=
  let a := x.year==2026 && x.individual
  let n := reduced37ths x
  let excess := (x.taxableWithout68+x.deductionsAfterOtherLimits-highestBracket26 x.filing).toNat
  [[clause (x.individual && n.isSome) False (.fractionalDollars (n.getD 0) 37)] ++
     missingEstimate n.isNone "Check indexed bracket and statutory version",
   baseLine a x.deductionsAfterOtherLimits,baseLine a excess,
   taxLine a "Apply after all other limits" ++
     [clause a False (.fractionalDollars (37*x.deductionsAfterOtherLimits - n.getD 0) 37)]]

/-- Absorb §170(b)(1)(I) in D,C,B,E,A,G order. Units are 1/200
    dollar to retain the exact half-percent floor at odd incomes. -/
def scaledGifts (v : Groups) : Groups :=
  ⟨200*v.cash,200*v.usual,200*v.other,200*v.capital,200*v.privateGain,
   200*v.conservation,200*v.ranch⟩

def floorShare (v : Groups) (n : Nat) : Groups :=
  let d := min n v.privateGain
  let c := min (n-d) v.capital
  let b := min (n-d-c) v.other
  let e := min (n-d-c-b) v.conservation
  let h := min (n-d-c-b-e) v.ranch
  let a := min (n-d-c-b-e-h) v.usual
  let g := min (n-d-c-b-e-h-a) v.cash
  ⟨g,a,b,c,d,e,h⟩

def floor170 (year base : Nat) (allowed : Groups) :=
  floorShare (scaledGifts allowed) (if year≥2026 then base else 0)

theorem split_preserves_floor (v : Groups) (n : Nat) :
    Charity.amount (floorShare v n) = min (Charity.amount v) n := by
  have step (a b k : Nat) : min k a + min (k-min k a) b = min k (a+b) := by omega
  simp only [Charity.amount,floorShare]
  omega

def floorCarry (anyExcessBeforeFloor : Bool) (lost : Groups) : Groups :=
  if anyExcessBeforeFloor then lost else {}

theorem floor_alone_cannot_carry (x : Groups) (base : Nat) :
    Charity.amount (floorCarry false (floor170 2026 base x)) = 0 := rfl

def currentCashNonitemizer (yr : Nat) (f : Filing) (electItemize : Bool)
    (base eligibleCurrentCash : Nat) :=
  if yr<2026 || electItemize then 0 else
    min eligibleCurrentCash (min (if f==.mfj then 2000 else 1000) (Charity.pct base 6))

/-- Compare itemizers on a common pre-itemization taxable base. Include
    only verified eligible gifts after the applicable percentage limits. -/
def giftAtTop (income otherItems base year : Nat) (v : Groups) : Option Nat := do
  let afterFloor := 200*Charity.amount v - Charity.amount (floor170 year base v)
  let gifts := (afterFloor+100)/200
  let q (n : Nat) : NetItemization := ⟨year,.single,true,(income:Int)-n,n⟩
  let before ← reduced37ths (q otherItems)
  let after ← reduced37ths (q (otherItems+gifts))
  -- All implicated dollars must be ordinary income in the highest bracket.
  guard ((income:Int)-otherItems-gifts ≥ (if year==2025 then 626350 else highestBracket26 .single))
  some (37*gifts+before-after)

theorem gift_deduction_in_top_band :
    giftAtTop 1000000 40000 1000000 2025 {cash:=50000} = some 1850000 ∧
    giftAtTop 1000000 40000 1000000 2026 {cash:=50000} = some 1575000 ∧
    currentCashNonitemizer 2026 .mfj false 80000 2500 = 2000 := by decide

end TaxLaw.IncomeDeductionsLaw
