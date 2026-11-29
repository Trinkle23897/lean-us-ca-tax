import TaxLaw.SeparateEmployerAndWorker
import TaxLaw.SharedPlans
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Abroad)
open California (Date)

/-- §406: entity, agreement and employment are determined under
    §3121(h),(l). §407: three-year (or shorter existence-period)
    aggregates at the close specified in (a)(2). 'otherFundedEmployer'
    here includes ANY other person providing funded contributions
    on the same remuneration. -/
def attributed (overseas : Bool) (a : Abroad) :=
   if overseas then EmployeePlan.deemedForeign a else EmployeePlan.deemedDomestic a

def QualifiesDomestically (a : Abroad) :=
  a.domesticParentAndSubsidiary ∧ a.votingInterestBP ≥ 8000 ∧
    ((a.threeYearGross=0 ∧ a.reasonableExpectationFirstIncomeYear) ∨
     (a.threeYearGross>0 ∧ 20*a.foreignSource ≥ 19*a.threeYearGross ∧
       10*a.activeBusiness ≥ 9*a.threeYearGross))

def ParentEmployer (overseas : Bool) (a : Abroad) :=
  a.citizenOrResident ∧ a.plan401aOr403a ∧ a.planNamesClass ∧ ¬a.otherFundedEmployer ∧
  (if overseas then a.foreignAffiliateAmericanEmployerWith3121l = true else QualifiesDomestically a)

theorem parent_as_plan_employer (overseas : Bool) (a : Abroad) :
    attributed overseas a ↔ ParentEmployer overseas a := by
  cases overseas <;> simp [attributed,EmployeePlan.deemedForeign,EmployeePlan.deemedDomestic,
      EmployeePlan.treatedEmployee,ParentEmployer,QualifiesDomestically] <;> grind

structure AffiliatedPay where
  employeeOfUnit : Abroad
  remunerationAsIfPaidByParent : Nat
  basicOrRegularRateUnderRegulation : Nat
  status414qTestedAtParentWithRemuneration : Bool
  paidByAmericanEmployerAsEquivalentOf3101 : Nat
  parentTaxYearEnds : Date
  unitYearStarts : Date
  unitYearEnds : Date
  verifiedPeriodAndEmployment : Bool
  deriving Repr, ToJson, FromJson

structure DeemedEmployment where
  payFor401a5And404 : Nat
  basicOrRegularRate : Nat
  highlyCompensatedAtParent : Bool
  treatedAsEmployeePaid3101 : Option Nat
  alsoDeemedFor72fAnd2039 : Bool
  allowedOtherTaxpayers : Nat
  actualEmployerDeduction : Nat
  actualEmployerTaxYearEnds : Date
  deriving Repr, DecidableEq, ToJson, FromJson

def validForeign (overseas : Bool) (x : AffiliatedPay) :=
  let a := x.employeeOfUnit
  x.verifiedPeriodAndEmployment && x.parentTaxYearEnds.valid &&
  x.unitYearStarts.valid && x.unitYearEnds.valid && x.unitYearStarts.stamp ≤ x.parentTaxYearEnds.stamp &&
  x.parentTaxYearEnds.stamp ≤ x.unitYearEnds.stamp &&
   (overseas || (a.votingInterestBP ≤ 10000 && max a.activeBusiness a.foreignSource ≤ a.threeYearGross))

def employment (overseas : Bool) (x : AffiliatedPay) : Option (Option DeemedEmployment) :=
  let a := x.employeeOfUnit
  if !validForeign overseas x then none
  else if !attributed overseas a then some none
  else
    let pair := EmployeePlan.deductionPair a
    some (some ⟨x.remunerationAsIfPaidByParent,x.basicOrRegularRateUnderRegulation,
       x.status414qTestedAtParentWithRemuneration,if overseas then some x.paidByAmericanEmployerAsEquivalentOf3101 else none,
       true,pair.1,pair.2,x.unitYearEnds⟩)

def AllocationToEmployer (o : Bool) (x : AffiliatedPay) (v : DeemedEmployment) :=
  v.payFor401a5And404 = x.remunerationAsIfPaidByParent ∧ v.basicOrRegularRate=x.basicOrRegularRateUnderRegulation ∧
  v.highlyCompensatedAtParent=x.status414qTestedAtParentWithRemuneration ∧
  (if o then v.treatedAsEmployeePaid3101=some x.paidByAmericanEmployerAsEquivalentOf3101
   else v.treatedAsEmployeePaid3101=none) ∧ v.alsoDeemedFor72fAnd2039 ∧
  v.allowedOtherTaxpayers=0 ∧ v.actualEmployerDeduction=x.employeeOfUnit.allowedIfDomesticEmployee ∧
  v.actualEmployerTaxYearEnds = x.unitYearEnds ∧
  x.unitYearStarts.stamp ≤ x.parentTaxYearEnds.stamp ∧ x.parentTaxYearEnds.stamp ≤ v.actualEmployerTaxYearEnds.stamp

theorem shift_to_year_containing_close (o : Bool) (x : AffiliatedPay) (v : Option DeemedEmployment) :
    employment o x = some v ↔ validForeign o x ∧
      ((¬ParentEmployer o x.employeeOfUnit ∧ v=none) ∨
       (ParentEmployer o x.employeeOfUnit ∧ ∃ d, v=some d ∧ AllocationToEmployer o x d)) := by
  simp only [←parent_as_plan_employer, employment]
  cases v with
  | none => simp
  | some d =>
    cases d
    simp [AllocationToEmployer,EmployeePlan.deductionPair]
    grind [validForeign]

def unitAt (o : Bool) (fromAbroad : Nat) : AffiliatedPay :=
  let a : Abroad := ⟨true,true,true,false,o,!o,8000,100,fromAbroad,90,false,24500⟩
  ⟨a,100000,96000,false,7650,⟨2025,12,31⟩,⟨2025,7,1⟩,⟨2026,6,30⟩,true⟩
end TaxLaw.RetirementLaw
