import TaxLaw.LegacyPlanBasis
import TaxLaw.AccountBasis
namespace TaxLaw.RetirementLaw
open Lean
/-- This is the state's exclusion *until distribution*. Loss of
    the exclusion alone does not imply that a payment is taxable.
    The legacy federal conformity facts refer to the editions
    specified in clauses (1), (2) and (3), respectively. -/
structure LegacyIncome where
  incomeYear : Nat
  contributionYear : Nat
  planThenInExistence : Bool
  conformed408or409ERISA1974 : Bool
  sepConformed408k1954 : Bool
  fromNondeductiblePortion : Bool
  conformed219And220And408And409of1954 : Bool
  paidByPlan : Bool
  distributedByLaw : Bool
  deriving Repr, ToJson, FromJson

def pendingIncome (x : LegacyIncome) : Option Bool :=
  if x.incomeYear < x.contributionYear then none
  else
    let before := x.planThenInExistence && x.contributionYear == 1975 &&
       x.conformed408or409ERISA1974 && x.incomeYear ≥ 1977
    let sep := x.sepConformed408k1954 && x.fromNondeductiblePortion
    let later := x.planThenInExistence && x.contributionYear ≥ 1982 &&
       x.conformed219And220And408And409of1954
    some (!x.paidByPlan && !x.distributedByLaw && (before || sep || later))

def DeferredSources (x : LegacyIncome) :=
  (x.planThenInExistence ∧ x.conformed408or409ERISA1974 ∧ x.contributionYear = 1975 ∧ 1977 ≤ x.incomeYear) ∨
  (x.fromNondeductiblePortion ∧ x.sepConformed408k1954) ∨
  (1982 ≤ x.contributionYear ∧ x.planThenInExistence ∧ x.conformed219And220And408And409of1954)

theorem until_distribution (x : LegacyIncome) (v : Bool) :
    pendingIncome x = some v ↔ x.contributionYear ≤ x.incomeYear ∧
      (v ↔ DeferredSources x ∧ ¬(x.paidByPlan ∨ x.distributedByLaw)) := by
  unfold pendingIncome DeferredSources
  cases v <;> simp <;> grind

/-- One class of traditional IRA outflow. The normal 8606
    proportion and the state legacy reduction are separate. -/
def computation8606 (ca : Bool) (q : Retirement.Basis × Nat) :=
  Retirement.account q.1 q.2 ca

deriving instance FromJson for Retirement.Recovery

def AfterFlow (ca : Bool) (q : Retirement.Basis × Nat) (r : Retirement.Recovery) :=
  let basis := if ca then q.1.nondeductibleByYearEndCA else q.1.nondeductibleByYearEndUS
  let old := if ca then q.1.legacyStateUnrecovered else 0
  r.exemptProrated = Retirement.ratioShare basis q.2 q.1.december31IncludingOutstandingRollovers.sum ∧
    r.exemptProrated+r.carryProrated = basis+q.1.nextYearTimelyNondeductible ∧
    r.exemptOld+r.carryOld = old ∧
    r.exemptProrated+r.exemptOld+r.taxable = q.2 ∧
    (r.carryOld = 0 ∨ r.taxable = 0)

theorem legacy_after_pool (ca : Bool) (q : Retirement.Basis × Nat) (v : Retirement.Recovery) :
    some (computation8606 ca q) = some v ↔ AfterFlow ca q v := by
  have h (b old n flow pool : Nat) := Retirement.account_balance b old n flow pool
  cases v
  simp only [computation8606,Retirement.account,Option.some.injEq,AfterFlow]
  generalize (if ca then _ else q.1.nondeductibleByYearEndUS) = b
  generalize (if ca then _ else 0) = old
  specialize h b old q.1.nextYearTimelyNondeductible q.2 q.1.december31IncludingOutstandingRollovers.sum
  simp only [Retirement.offset,Retirement.Recovery.mk.injEq] at *
  omega

def extraAccount (legacy : Nat) : Retirement.Basis × Nat :=
  (⟨12000,12000,legacy,0,[31000,23000]⟩,6000)
def firstIRA (year : Nat) : LegacyIncome :=
  ⟨year,1975,true,true,false,false,false,false,false⟩
end TaxLaw.RetirementLaw
