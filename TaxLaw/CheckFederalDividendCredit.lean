import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalRateBands

namespace TaxLaw.CheckFederalDividendCredit
open Lean StatutoryCheck

open CheckFederalOrdinary (Owner)
open CheckFederalRateBands (Mix)

-- I1116, foreign-source qualified dividends. The separate baskets
-- and the rate allocation within each have already been sourced.
structure Category where
  atZero : Nat
  at15 : Nat
  at20 : Nat
  electedOrdinary4952 : Nat
  deriving Repr, ToJson, FromJson

def net (d : Category) := d.atZero+d.at15+d.at20

structure Facts where
  owner : Owner
  worksheetIncome : Nat
  amounts : Mix
  foreignNetCapitalOrDistributions : Nat
  categories : List Category
  amtOrdinaryRateIfSubject : Option Nat
  electException : Bool
  deriving Repr, ToJson, FromJson

def maximum : Owner → Nat
  | .individual .mfj _ | .individual .qss _ => 394600
  | .individual .. => 197300
  | .estate | .trust => 11450

def foreignTotal (x : Facts) := (x.categories.map net).sum

def adjust (x : Facts) :=
  let ordinary := x.worksheetIncome-x.amounts.capital-x.amounts.qualifiedDividends
  let tax := CheckFederalRateBands.assess x.owner x.worksheetIncome x.amounts
  let applies := ordinary > 0 && tax.taxFormDollars < tax.entireAtOrdinaryDollars
  let mayElect := ordinary ≤ maximum x.owner && x.amtOrdinaryRateIfSubject.all (· ≤ 26) &&
    foreignTotal x + x.foreignNetCapitalOrDistributions < 20000
  applies && !(x.electException && mayElect)

def required (x : Facts) : Prop :=
  let t := CheckFederalRateBands.ruleH x.owner x.worksheetIncome x.amounts
  x.amounts.capital+x.amounts.qualifiedDividends < x.worksheetIncome ∧
  t.entireAtOrdinaryDollars > t.taxFormDollars ∧
  (x.electException = false ∨
    maximum x.owner+x.amounts.qualifiedDividends+x.amounts.capital < x.worksheetIncome ∨
    (∃ r, x.amtOrdinaryRateIfSubject = some r ∧ r > 26) ∨
    x.foreignNetCapitalOrDistributions + foreignTotal x ≥ 20000)

theorem resident_or_estate (x : Facts) : adjust x = true ↔ required x := by
  simp only [adjust,required,CheckFederalRateBands.smaller_amount]
  cases x.amtOrdinaryRateIfSubject <;> simp <;> grind

def amount (reduce : Bool) (d : Category) :=
  10000*d.electedOrdinary4952 + if reduce then 4054*d.at15+5405*d.at20 else 10000*net d

def reduced (reduce : Bool) (d : Category) :=
  10000*(net d+d.electedOrdinary4952) -
    (if reduce then 10000*d.atZero+5946*d.at15+4595*d.at20 else 0)

theorem adjustment_only (a : Bool) (d : Category) : amount a d = reduced a d := by
  cases a <;> simp [amount,reduced,net] <;> omega

structure Result where
  adjusted : Bool
  dividendLine1aDollarTenThousandths : List Nat
  deriving Repr, DecidableEq, ToJson

def missing := "Reconcile foreign-source qualified dividends and the applicable AMT ordinary rate"
def valid (x : Facts) :=
  foreignTotal x ≤ x.amounts.qualifiedDividends &&
    x.amtOrdinaryRateIfSubject.all (fun n => n == 0 || n == 26 || n == 28)

def run (x : Facts) : Outcome Result :=
  if valid x then
    let a := adjust x
    .ordinary ⟨a,x.categories.map (amount a)⟩
  else .needs missing

def law (x : Facts) (y : Outcome Result) : Prop :=
  (valid x = false ∧ y = .needs missing) ∨
    (valid x = true ∧ ∃ b, (b = true ↔ required x) ∧
      y = .ordinary ⟨b,x.categories.map (reduced b)⟩)

theorem foreign_baskets (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  simp only [run,law,← resident_or_estate,funext (adjustment_only (adjust x))]
  cases valid x <;> cases adjust x <;> simp [eq_comm]

def taxpayer : Facts :=
  ⟨.individual .single false,197300,⟨0,20000,0,0⟩,0,[⟨0,19999,0,0⟩],none,true⟩

theorem foreign_exception_edges :
    adjust taxpayer = false ∧ adjust {taxpayer with foreignNetCapitalOrDistributions := 1} = true ∧
    adjust {taxpayer with amtOrdinaryRateIfSubject := some 28} = true := by decide +kernel

end TaxLaw.CheckFederalDividendCredit
