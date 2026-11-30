import TaxLaw.EmployerPlanConformity
import TaxLaw.DebtWorthlessness
namespace TaxLaw.CompanyGroupLaw
open Lean
open DebtCost (TaxCost Charge route)
deriving instance Repr,ToJson,FromJson for Charge
deriving instance Repr,ToJson,DecidableEq for TaxCost

/-- Unique expense items after allocation. Denial under Article
    3 takes priority over both affirmative lists. -/
structure ExpenseAmount where
   article1 : Bool
   article2 : Bool
   barredByArticle3 : Bool
   dollars : Nat
   deriving Repr,ToJson,FromJson

def costAllowed (r : ExpenseAmount) :=
   if !r.barredByArticle3 && (r.article1 || r.article2) then r.dollars else 0

def netCompany (x : Int × List ExpenseAmount) :=
   x.1 - (x.2.map costAllowed).sum

def increaseInDeductions (l : List ExpenseAmount) :=
   (l.map fun t => if t.barredByArticle3 then 0 else
        if t.article1 then t.dollars else if t.article2 then t.dollars else 0).sum

theorem net_after_both_articles (x : Int × List ExpenseAmount) (v : Int) :
   some (netCompany x)=some v ↔ v+increaseInDeductions x.2=x.1 := by
   have e : (x.2.map costAllowed).sum=increaseInDeductions x.2 := by
     unfold increaseInDeductions
     congr 2
     funext t
     simp [costAllowed];grind
   simp [netCompany,e];omega

/-- Assigned taxes of this year under §24345. The input resolves
    income and dividend levies under (b),(f), and general water
    district principal assessments on all lands under (c).
    Acquisition/disposition overrides an ordinary sales deduction. -/
structure AnnualTaxCost where
   paidOrAccruedInYear : Bool
   item : Charge
   value : Nat
   waterPrincipalGeneralAssessment : Bool
   deriving Repr,ToJson,FromJson

def taxCost (p : AnnualTaxCost) :=
   if !p.paidOrAccruedInYear then TaxCost.deduct 0 else
   match p.item with
   | .localBenefit _ => if p.waterPrincipalGeneralAssessment then .deduct p.value
                         else route p.item p.value
   | item => route item p.value

def chargeRule (x : AnnualTaxCost) : Charge → TaxCost
    | .otherTaxOrLicense => .deduct x.value
    | .part11 | .incomeOrProfitOrEliminatedDividend => .deduct 0
    | .localBenefit maintenance => .deduct (if x.waterPrincipalGeneralAssessment then x.value
                                             else min maintenance x.value)
    | .federalStamp => .reviewTradeDeduction
    | .salesUse business credit asset =>
       if credit then .reviewCredit
       else if asset=some false then .reduceProceeds x.value
       else if asset=some true then .increaseCost x.value
       else .deduct (if business then x.value else 0)

theorem expense_cost_or_proceeds (x : AnnualTaxCost) (v : TaxCost) :
    some (taxCost x)=some v ↔
    (x.paidOrAccruedInYear ∧ v=chargeRule x x.item) ∨
    (¬x.paidOrAccruedInYear ∧ v=.deduct 0) := by
    cases m : x.item
    case salesUse a b c =>
      cases b <;> cases c <;> simp [taxCost,chargeRule,route,m] <;> grind
    all_goals simp [taxCost,chargeRule,route,m,Nat.min_comm];grind

inductive Change where
    | interest1993 | employeeBenefits2017 | buyback | drugAssessment
    deriving DecidableEq

/-- Input names the public-law amendment or federal excise.
    The flag means apply the specified limitation or disallowance.
    For §24430 the flag means disregard the stated amendment. -/
def stateModification (k : Change) (x : Nat × String) :=
   match k with
   | .interest1993 => x.1≥1996 && x.2=="PL103-66/13228/163"
   | .employeeBenefits2017 => x.2=="PL115-97/13304/274"
   | .buyback => x.2=="4501"
   | .drugAssessment => x.2=="5000D"

theorem change_identifies_provision (k : Change) (x : Nat × String) (v : Bool) :
    some (stateModification k x)=some v ↔
    (v ↔ (k=.buyback ∧ x.2="4501") ∨ (k=.drugAssessment ∧ x.2="5000D") ∨
     (k=.employeeBenefits2017 ∧ x.2="PL115-97/13304/274") ∨
     (k=.interest1993 ∧ x.2="PL103-66/13228/163" ∧ 1996≤x.1)) := by
    rw [Option.some.injEq,Bool.eq_iff_iff];cases k <;> simp [stateModification] <;> grind

def reconciledDeductions : Int × List ExpenseAmount :=
   (95000,[⟨true,true,false,12000⟩,⟨false,true,false,7000⟩,⟨true,false,true,5200⟩])
end TaxLaw.CompanyGroupLaw
