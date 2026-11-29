import TaxLaw.PrincipalHomeAndUtility
import TaxLaw.InterestReturn
namespace TaxLaw.AnnualTaxLaw
open Lean
open Interest (Business BusinessAmounts excepted small)

def eligibleYearInterest (x : Business) := (Interest.checkBusiness x).toOption

def AnnualExpense (x : Business) (r : BusinessAmounts) :=
  let total := x.current + x.priorUS
  let cap := x.businessInterestIncome + x.floorExpense + (x.adjustedTaxableIncome.toNat*3+5)/10
  r.californiaCurrent=x.current ∧ r.computedCap=cap ∧
  (r.within163j ↔ ¬excepted x.activity ∧ (x.taxShelter ∨ ¬small x.preceding)) ∧
  (r.within163j → r.federalAllowed=min cap total) ∧ (¬r.within163j → r.federalAllowed=total) ∧
  r.federalAllowed+r.federalForNextYear+r.excessForPartners=total ∧
  (x.entity = .partnership → r.federalForNextYear=0) ∧
  (x.entity ≠ .partnership → r.excessForPartners=0)

theorem current_and_retained_interest (x : Business) (v : BusinessAmounts) :
    eligibleYearInterest x=some v ↔ Interest.businessValid x ∧ AnnualExpense x v := by
  obtain ⟨i,c,f,y,e,a⟩ := v
  have g : Interest.applies x ↔ ¬excepted x.activity ∧ (x.taxShelter ∨ ¬small x.preceding) := by
    simp [Interest.applies]
  unfold AnnualExpense
  rw [←g]
  cases ok : Interest.businessValid x
  · simp [ok,eligibleYearInterest,Interest.checkBusiness,Except.toOption]
  simp only [eligibleYearInterest,Interest.checkBusiness,ok,↓reduceIte,Except.toOption,
             Interest.business,Interest.carryAt,Interest.ceiling,Interest.shareATI]
  cases Interest.applies x <;> by_cases k : x.entity = .partnership <;> cases i <;>
    simp [k] <;> omega

/-- The catch-up under RTC §§17224(b),24344.5(c) is separate
    from the ordinary §163(e) deduction in the year of disposition.
    A signed difference is reported for review if negative. -/
structure Discount where
  issued : Nat
  periodBegins : Nat
  retiredSoldOrDisposedInPeriodBeginning : Nat
  federalCurrent : Nat
  pre1987Federal : Nat
  pre1987California : Nat
  deriving Repr, ToJson, FromJson

def matchDebt (q : Discount) : Option Nat × Int :=
  (if 19870101≤q.periodBegins && q.periodBegins<q.retiredSoldOrDisposedInPeriodBeginning then
     some q.federalCurrent else none,
   if 19841231<q.issued && q.periodBegins==q.retiredSoldOrDisposedInPeriodBeginning then
     (q.pre1987Federal:Int)-q.pre1987California else 0)

theorem old_discount_at_exit (q : Discount) (v : Option Nat × Int) :
    some (matchDebt q)=some v ↔
    Rules.Clauses (19870101≤q.periodBegins) (q.retiredSoldOrDisposedInPeriodBeginning≤q.periodBegins)
      none (some q.federalCurrent) none v.1 ∧
    Rules.Clauses (q.periodBegins=q.retiredSoldOrDisposedInPeriodBeginning) (q.issued≤19841231)
      0 ((q.pre1987Federal:Int)-q.pre1987California) 0 v.2 := by
  obtain ⟨a,b⟩ := v
  cases a <;> simp [matchDebt,Rules.Clauses] <;> grind

def bondYears (y : Nat) : Discount := ⟨19850101,y,20250101,1800,4200,3400⟩
end TaxLaw.AnnualTaxLaw
