import TaxLaw.IncomeOrderOfReturnYears
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Prior)

/-- §§668(a)(3)–(5), 3520 lines 45–47. Input is in integral
    dollars. The rational number of years is kept as a numerator
    and denominator until the next weighted withdrawal, rounded
    to a dollar. This is separate from §666's FIFO allocation. -/
structure History3520 where
  aggregate : Nat
  weighted : Nat
  current : Nat
  distributions : Nat
  deriving Repr, ToJson, FromJson

structure NextYear where
  accumulationUsed : Nat
  weightRemoved : Nat
  annualUNI : Nat
  weightedUNI : Nat
  deriving DecidableEq, Repr, ToJson

def advance3520 (x : History3520) : Option NextYear :=
  if x.aggregate>x.weighted || (x.aggregate==0 && x.weighted != 0) ||
      x.distributions>x.aggregate+x.current then none
  else
    let excess := x.distributions-x.current
    let remove := DRD.ratio excess x.aggregate x.weighted
    let uni := x.aggregate+x.current-x.distributions
    some ⟨excess,remove,uni,x.weighted-remove+uni⟩

def Proportionate (x : History3520) (v : NextYear) :=
   x.aggregate≤x.weighted ∧ (x.aggregate=0 → x.weighted=0) ∧
   v.accumulationUsed=x.distributions-x.current ∧
   v.weightRemoved=DRD.ratio v.accumulationUsed x.aggregate x.weighted ∧
   v.annualUNI+x.distributions=x.aggregate+x.current ∧
   v.weightedUNI+v.weightRemoved=x.weighted+v.annualUNI

theorem weight_increases_by_remaining_uni (x : History3520) (v : NextYear) :
    advance3520 x=some v ↔ Proportionate x v := by
  have bound (h : x.distributions≤x.aggregate+x.current) :
      DRD.ratio (x.distributions-x.current) x.aggregate x.weighted ≤ x.weighted := by
    exact share_bound ⟨x.distributions-x.current,x.aggregate⟩ (by dsimp; omega) x.weighted
  cases v
  simp [advance3520,Proportionate]
  grind

def example3520 : History3520 :=
  let balances : List (Nat × Nat) := [(6,25),(5,54),(4,87),(3,124),(2,60),(1,0)]
  let years := balances.map fun (age,uni) => Prior.mk age uni 0 0 0 0
  let (weight,total) := TrustIncome.yearsWeighted years
  ⟨total,weight,100,200⟩

theorem irs_weighted_example :
  example3520.aggregate=350 ∧ example3520.weighted=1260 ∧
  advance3520 example3520=some ⟨100,360,250,1150⟩ ∧
  (1260:Nat)*10=36*350 ∧ (1150:Nat)*10=46*250 := by decide +kernel

deriving instance Repr, ToJson, FromJson for Reciprocal.Span

/-- Interest for a wholly post-1995 period. A valid uninterrupted
    §6621 schedule from the applicable start date to distribution
    must be supplied. Cash excludes deemed taxes. -/
structure InterestPeriod where
  amount : Nat
  partialTax : Nat
  confirmedPost1995Spans : List Reciprocal.Span
  deriving Repr, ToJson, FromJson

def interestAndDeduction (x : InterestPeriod) : Option (Nat × Nat) :=
  if x.partialTax>x.amount then none
  else some (TrustIncome.charge x.amount x.partialTax x.confirmedPost1995Spans,0)

theorem interest_capped_and_nondeductible (x : InterestPeriod) (v : Nat × Nat) :
    interestAndDeduction x=some v ↔
     let raw := Reciprocal.interestCents (100*x.partialTax) x.confirmedPost1995Spans
     v.2=0 ∧ v.1+100*x.partialTax ≤ 100*x.amount ∧ v.1≤raw ∧
       (v.1=raw ∨ v.1+100*x.partialTax=100*x.amount) := by
   cases v
   simp [interestAndDeduction,TrustIncome.charge];omega
end TaxLaw.FiduciaryLaw
