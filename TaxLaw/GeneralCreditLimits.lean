import TaxLaw.AccessExpenseBands
namespace TaxLaw.ExpenseLaw
open Lean
/-- Form 3800. The input is net of subparts A and B.
    Dollar units. Credit buckets include relevant carryovers;
    no direct payment or transferable-credit election. -/
structure IncomeLimit where
  corporation : Bool
  netRegularTax : Nat
  netIncomeTax : Nat
  tentativeMinimum : Nat
  allocated25k : Nat
  deriving Repr, ToJson, FromJson

inductive CreditSet where
 | ordinary | empowermentZone | specified
 deriving DecidableEq, Repr, ToJson, FromJson

def effectiveTMT (l : IncomeLimit) : CreditSet → Nat
 | .ordinary => l.tentativeMinimum
 | .empowermentZone => (3*l.tentativeMinimum+2)/4
 | .specified => 0

def limit38 (l : IncomeLimit) (k : CreditSet) :=
 let floorTax := if l.corporation then (l.netIncomeTax-l.allocated25k+2)/4
    else max ((l.netRegularTax-l.allocated25k+2)/4) (effectiveTMT l k)
 l.netIncomeTax-floorTax

theorem sequential_floors (l : IncomeLimit) :
    limit38 l .ordinary≤limit38 l .empowermentZone ∧
    limit38 l .empowermentZone≤limit38 l .specified ∧
    limit38 l .specified≤l.netIncomeTax := by
  cases h : l.corporation <;> simp [limit38,h,effectiveTMT];omega

theorem regular_company_limit (l : IncomeLimit) (k : CreditSet)
     (c : l.corporation) (singleCompany : l.allocated25k=25000) :
    limit38 l k=Research.corpRoom l.netIncomeTax := by simp [limit38,c,singleCompany,Research.corpRoom]

def splitThreshold (mfsAndSpouseCredits : Bool × Bool) :=
   if mfsAndSpouseCredits.1 && mfsAndSpouseCredits.2 then 12500 else 25000

theorem spouse_has_credit (x : Bool × Bool) (n : Nat) :
  some (splitThreshold x)=some n ↔
      (x.1 ∧ x.2 ∧ n=12500) ∨ ((¬x.1 ∨ ¬x.2) ∧ n=25000) := by
  simp [splitThreshold];grind

structure Baskets where
  ordinary : Nat
  empowermentZone : Nat
  specified : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def use38 (t : IncomeLimit × Baskets) : Option Baskets :=
 let (s,c) := t
 if s.allocated25k>25000 || s.netRegularTax>s.netIncomeTax then none else
 let a := min c.ordinary (limit38 s .ordinary)
 let b := min c.empowermentZone (limit38 s .empowermentZone-a)
 let d := min c.specified (limit38 s .specified-a-b)
 some ⟨a,b,d⟩

def Maximized (soFar available ceiling used : Nat) :=
 soFar+used≤ceiling ∧ used≤available ∧ (used=available ∨ soFar+used=ceiling)

def Within3800 (s : IncomeLimit) (c used : Baskets) :=
 s.allocated25k≤25000 ∧ s.netRegularTax≤s.netIncomeTax ∧
 Maximized 0 c.ordinary (limit38 s .ordinary) used.ordinary ∧
 Maximized used.ordinary c.empowermentZone (limit38 s .empowermentZone) used.empowermentZone ∧
 Maximized (used.ordinary+used.empowermentZone) c.specified (limit38 s .specified) used.specified ∧
 used.ordinary+used.empowermentZone+used.specified≤s.netIncomeTax

theorem no_double_capacity (t : IncomeLimit × Baskets) (v : Baskets) :
    use38 t=some v ↔ Within3800 t.1 t.2 v := by
  obtain ⟨l,c⟩ := t
  obtain ⟨a,b,d⟩ := v
  have span := sequential_floors l
  simp [use38,Within3800,Maximized]
  omega

/-- The average is over the statutory period after the §448
    group and short-year rules. A partner/shareholder must
    independently meet the test in the specified year. -/
structure ResearchSize where
  unlistedCorporationPartnershipOrSoleOwner : Bool
  averageGross : Nat
  ownerAverageIfRequired : Option Nat
  deriving Repr, ToJson, FromJson

def sizeClass (s : ResearchSize) : CreditSet :=
  if s.unlistedCorporationPartnershipOrSoleOwner && s.averageGross≤50000000 &&
      s.ownerAverageIfRequired.all (·≤50000000) then .specified else .ordinary

theorem small_research_business (s : ResearchSize) (v : CreditSet) :
    some (sizeClass s)=some v ↔
      v≠.empowermentZone ∧ (v=.specified ↔ s.unlistedCorporationPartnershipOrSoleOwner ∧
        s.averageGross≤50000000 ∧ ∀ a, s.ownerAverageIfRequired=some a → a≤50000000) := by
  cases v <;> cases h : s.ownerAverageIfRequired <;> simp [sizeClass,h] <;> grind

def buckets (corporate : Bool) : IncomeLimit × Baskets :=
  (⟨corporate,40000,40000,20000,25000⟩,⟨30000,10000,12000⟩)
def ownerAverage (a : Nat) : ResearchSize := ⟨true,9000000,some a⟩
end TaxLaw.ExpenseLaw
