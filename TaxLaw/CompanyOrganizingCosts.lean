import TaxLaw.ExciseOnBuybacks
import TaxLaw.PartnerBookAndCost
namespace TaxLaw.CompanyGroupLaw
open Lean
open Improvement (Form creation initial validPeriod)
open California (Date)

/-- One elected pool. Durations count months beginning with the
    month of business commencement. Carry exact fractions until
    presenting a dollar amount on a return. -/
structure PoolYear where
   cost : Nat
   initialTaxYear2010StartUp : Bool
   monthsElected : Nat
   monthsBefore : Nat
   monthsAtYearEnd : Nat
   deriving Repr,ToJson,FromJson

def firstExpense (x : PoolYear) := if x.initialTaxYear2010StartUp then
    min x.cost (10000-(x.cost-60000)) else initial x.cost

def elapsedRecovery (x : PoolYear) (n : Nat) :=
  if n=0 then 0 else
    firstExpense x*x.monthsElected + (x.cost-firstExpense x)*min x.monthsElected n

structure ExpenseYear where
   immediate : Nat
   yearlyNumerator : Nat
   monthsDenominator : Nat
   remainingNumerator : Nat
   deriving DecidableEq,Repr,ToJson

def poolForPeriod (x : PoolYear) : ExpenseYear :=
   let earlier := elapsedRecovery x x.monthsBefore
   let now := elapsedRecovery x x.monthsAtYearEnd
   ⟨if x.monthsBefore==0 && x.monthsAtYearEnd>0 then firstExpense x else 0,
     now-earlier,x.monthsElected,x.monthsElected*x.cost-now⟩

theorem all_periods_conserve_cost (p : PoolYear) (dated : p.monthsBefore≤p.monthsAtYearEnd) :
   (poolForPeriod p).yearlyNumerator + elapsedRecovery p p.monthsBefore +
        (poolForPeriod p).remainingNumerator = p.cost*p.monthsElected := by
   have limit : firstExpense p≤p.cost := by unfold firstExpense initial;split <;> omega
   have order : elapsedRecovery p p.monthsBefore≤elapsedRecovery p p.monthsAtYearEnd := by
      have mul := Nat.mul_le_mul_left (p.cost-firstExpense p)
        (show min p.monthsElected p.monthsBefore≤min p.monthsElected p.monthsAtYearEnd by omega)
      unfold elapsedRecovery
      split <;> split <;> omega
   have full : firstExpense p*p.monthsElected+(p.cost-firstExpense p)*p.monthsElected =
      p.cost*p.monthsElected := by rw [←Nat.add_mul,Nat.add_sub_of_le limit]
   have upper : elapsedRecovery p p.monthsAtYearEnd≤p.cost*p.monthsElected := by
      have mul := Nat.mul_le_mul_left (p.cost-firstExpense p)
         (Nat.min_le_left p.monthsElected p.monthsAtYearEnd)
      unfold elapsedRecovery;split <;> omega
   simp only [poolForPeriod,Nat.mul_comm p.monthsElected p.cost]
   omega

structure OrganizingYear where
   eligibleCorporation : Bool
   expenditure : Form
   paidOrIncurred : Date
   electedTaxYearBegan : Date
   monthsBeforeYear : Nat
   underRegulationByReturnDeadlineWithExtensions : Bool
   periodAdheredToSinceElection : Bool
   deriving Repr,ToJson,FromJson

def electsCost (state : Bool) (x : OrganizingYear) :=
   x.underRegulationByReturnDeadlineWithExtensions && x.periodAdheredToSinceElection &&
   x.expenditure.timelyElected && (!state ||
      (x.electedTaxYearBegan.year≥1961 && 19610623≤x.paidOrIncurred.stamp))

def organizationPool (x : OrganizingYear) : PoolYear :=
   ⟨x.expenditure.cost,false,x.expenditure.chosenAndRetainedMonths,
        x.monthsBeforeYear,x.expenditure.activeMonths⟩

def permittedStart (state : Bool) (x : OrganizingYear) :=
   x.paidOrIncurred.valid && x.electedTaxYearBegan.valid &&
    x.monthsBeforeYear≤x.expenditure.activeMonths &&
      (if state then x.paidOrIncurred.year≥2005 else x.paidOrIncurred.stamp>20041022)

def createdEntity (state : Bool) (x : OrganizingYear) : Option (Option ExpenseYear) :=
   if !permittedStart state x then none else
   if x.eligibleCorporation && electsCost state x && creation x.expenditure &&
         validPeriod state x.expenditure then some (some (poolForPeriod (organizationPool x)))
   else some none

def eligibleFormation (p : Form) :=
   p.incidentToCreation ∧ p.chargeableToCapital ∧ p.amortizableIfLimitedLife ∧ ¬p.syndicationOrSaleOfShares

theorem three_characteristics (x : Form) (v : Bool) :
   some (creation x)=some v ↔ (v ↔ eligibleFormation x) := by
    rw [Option.some.injEq,Bool.eq_iff_iff];simp [eligibleFormation,creation,and_assoc,iff_comm]

theorem timely_and_continuing (s : Bool) (x : OrganizingYear) (v : Bool) :
    some (electsCost s x)=some v ↔
    (v ↔ x.expenditure.timelyElected ∧ x.underRegulationByReturnDeadlineWithExtensions ∧
     x.periodAdheredToSinceElection ∧ (s → 1960<x.electedTaxYearBegan.year ∧
        19610623≤x.paidOrIncurred.stamp)) := by
   rw [Option.some.injEq,Bool.eq_iff_iff];simp [electsCost];grind

def applicableTerm (s : Bool) (x : OrganizingYear) :=
    x.eligibleCorporation ∧ eligibleFormation x.expenditure ∧ electsCost s x ∧
     180≤x.expenditure.chosenAndRetainedMonths ∧ (¬s → x.expenditure.chosenAndRetainedMonths≤180)

theorem elected_amortization (s : Bool) (x : OrganizingYear) (v : Option ExpenseYear) :
   createdEntity s x=some v ↔ permittedStart s x ∧
     ((applicableTerm s x ∧ v=some (poolForPeriod (organizationPool x))) ∨
       (¬applicableTerm s x ∧ v=none)) := by
   have defn := (three_characteristics x.expenditure _).mp rfl
   have elected := (timely_and_continuing s x _).mp rfl
   cases s <;> simp [createdEntity,applicableTerm,validPeriod,defn] <;> grind

def openedFor (cost months : Nat) : OrganizingYear :=
    ⟨true,⟨true,true,true,false,cost,true,months,12⟩,
       ⟨2025,1,1⟩,⟨2025,1,1⟩,0,true,true⟩
end TaxLaw.CompanyGroupLaw
