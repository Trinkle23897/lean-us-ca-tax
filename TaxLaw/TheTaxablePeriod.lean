import TaxLaw.OfStatesAndCountries
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
open Conform (Closing Period CompanyPeriod fiscal corporateFY corporateYear chapter2)
deriving instance Repr,ToJson,FromJson for CompanyPeriod
def closesFiscal (company : Bool) (q : Closing) : Option Bool :=
 if q.last.valid then some (fiscal company q) else none
theorem shorter_corporate_year (company : Bool) (q : Closing) (v : Bool) :
 closesFiscal company q=some v ↔ q.last.valid ∧
    (v=true ↔ q.last.month≠12 ∧
      ¬{q.last with day:=q.last.day+1}.valid ∧
      (q.durationMonths=12 ∨ (company ∧ 0 < q.durationMonths ∧ q.durationMonths<12))) := by
  simp [closesFiscal,fiscal,Conform.closes];grind
def forPerson (q : Bool × Bool) : Period := Conform.personalPeriod q.1 q.2
theorem fractional_return_first (p : Bool × Bool) (v : Period) :
 some (forPerson p)=some v ↔ (p.2 ∧ v=.shortReturn) ∨
    (¬p.2 ∧ ((p.1 ∧ v=.fiscal) ∨ (¬p.1 ∧ v=.calendar))) := by
  unfold forPerson Conform.personalPeriod;grind

def periodByYear (incomeYearTerm : Bool) (p : CompanyPeriod) : Option Period :=
  if corporateFY p then
     some (if incomeYearTerm then Conform.incomeYear p else corporateYear p)
  else none
def transitional (i : Bool) (p : CompanyPeriod) :=
  i && (p.startYear < 2000 || p.firstYearBeginningAfter1999)
def formerlyComputed (p : CompanyPeriod) :=
  p.startYear < 2000 && p.referenceToComputationPeriod
theorem four_company_periods (i : Bool) (p : CompanyPeriod) (v : Period) :
 periodByYear i p=some v ↔ p.regime∈[.ch1_5,.ch2,.ch2_5,.ch3,.ch4] ∧
    0<p.lengthMonths ∧ p.lengthMonths≤12 ∧
   ((transitional i p ∧ ((chapter2 p ∧ p.partOfYear ∧ v=.shortReturn) ∨
        (¬(chapter2 p ∧ p.partOfYear) ∧ v=.computed))) ∨
    (¬transitional i p ∧ ((formerlyComputed p ∧ v=.earlierIncome) ∨
      (¬formerlyComputed p ∧ v=(if chapter2 p then .payable else .computed))))) := by
  cases i <;> simp [periodByYear,corporateFY,corporateYear,Conform.incomeYear,
                    formerlyComputed,transitional] <;>grind
theorem periods_agree (p : CompanyPeriod) (since : p.startYear ≥ 2000)
    (afterFirst : p.firstYearBeginningAfter1999 = false) :
    periodByYear true p=periodByYear false p := by
 simp [periodByYear,Conform.income_year_current p since afterFirst]
end TaxLaw.ConstructionLaw
