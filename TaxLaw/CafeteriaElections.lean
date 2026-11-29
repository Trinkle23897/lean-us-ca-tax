import TaxLaw.CommuteExclusions
namespace TaxLaw.ExclusionLaw
open Lean
-- Section 125(d)-(f) and (i). A benefit must be assessed with
-- §125(a) applied. Qualifying as a choice need not make the entire
-- value tax-free (e.g. excess §79 coverage).
inductive Elective where
 | excess79Only | permittedByRegulations | only106b117127or132 | otherExpressExclusion | taxable
 deriving Repr,ToJson,FromJson,DecidableEq
structure ElectiveBenefit where
 qualification : Elective
 marketedAdvertisedOrOfferedAsLongTermCare : Bool
 exchange1301QualifiedHealthPlan : Bool
 qualifiedEmployerOfferingGroupMarketOnExchange : Bool
 employerPaidHealthFSA : Bool
 planMaxSalaryReduction? : Option Nat
 deriving Repr,ToJson,FromJson
def allowedChoice (p : ElectiveBenefit) :=
 p.qualification != .only106b117127or132 && p.qualification != .taxable &&
 !p.marketedAdvertisedOrOfferedAsLongTermCare &&
 (!p.exchange1301QualifiedHealthPlan || p.qualifiedEmployerOfferingGroupMarketOnExchange) &&
 (!p.employerPaidHealthFSA || p.planMaxSalaryReduction?.any (· ≤ 3300))
def QualifiedChoice (p : ElectiveBenefit) : Prop :=
 p.qualification∈[.excess79Only,.permittedByRegulations,.otherExpressExclusion] ∧
 ¬p.marketedAdvertisedOrOfferedAsLongTermCare ∧
 (p.exchange1301QualifiedHealthPlan → p.qualifiedEmployerOfferingGroupMarketOnExchange) ∧
 (p.employerPaidHealthFSA → ∃ m, p.planMaxSalaryReduction?=some m ∧ m≤3300)
theorem health_plan_limit (p : ElectiveBenefit) (v : Bool) :
 some (allowedChoice p)=some v ↔ (v=true ↔ QualifiedChoice p) := by
 have q : p.qualification∈[Elective.excess79Only,.permittedByRegulations,.otherExpressExclusion] ↔
     p.qualification≠.only106b117127or132 ∧ p.qualification≠.taxable := by
   cases p.qualification <;> simp
 cases h : p.planMaxSalaryReduction? <;> simp [allowedChoice,sameAnswer v,QualifiedChoice,h,q] <;> grind

def flexibleAllowance (x : SchoolIndex) : Option Nat :=
 if x.startYear<2013 then none
 else if x.startYear=2013 then some 2500
 else if x.denominator=0 then none else some (2500+50*(50*x.adjustment/x.denominator))
theorem flexible_index (x : SchoolIndex) (v : Nat) :
 flexibleAllowance x=some v ↔ (x.startYear=2013 ∧ v=2500) ∨
 (x.startYear>2013 ∧ x.denominator>0 ∧ v=2500+50*(50*x.adjustment/x.denominator)) := by
 simp [flexibleAllowance];grind
def healthFlex (maximum : Nat) : ElectiveBenefit :=
 ⟨.otherExpressExclusion,false,false,false,true,some maximum⟩

-- 401(k) is limited to the eligible profit-sharing, stock bonus
-- or rural cooperative plan trust contribution.
inductive Delayed where
  | no | qualifying401kArrangement | hsa223
  | schoolPostRetirementGroupLife (allBeforeRetirement neverCashSurrender : Bool)
  | otherDeferral
  deriving Repr,ToJson,FromJson,DecidableEq
def deferralException (p : Delayed) : Bool × Bool :=
 match p with
 | .schoolPostRetirementGroupLife a b => (a && b,a && b)
 | .otherDeferral => (false,false)
 | _ => (true,false)
theorem exceptions_per_portion (p : Delayed) (v : Bool × Bool) :
 some (deferralException p)=some v ↔
 (v.2=true ↔ p=.schoolPostRetirementGroupLife true true) ∧
 (v.1=true ↔ v.2=true ∨ p=.no ∨ p=.qualifying401kArrangement ∨ p=.hsa223) := by
 rcases v with ⟨a,b⟩
 cases p <;> simp [deferralException] <;> grind

structure ReserveAccount where
  reserveComponentOrder : Bool
  daysIfFinite : Option Nat
  ordered : California.Date
  lastReimbursementForOrderPlanYear : California.Date
  paidToIndividual : California.Date
  drawn : Nat
  available : Nat
  deriving Repr,ToJson,FromJson
def reserveProtected (x : ReserveAccount) : Option Bool :=
 if !x.ordered.valid || !x.lastReimbursementForOrderPlanYear.valid || !x.paidToIndividual.valid then none
 else some (x.reserveComponentOrder && x.daysIfFinite.all (·≥180) &&
   x.ordered.stamp≤x.paidToIndividual.stamp &&
   x.paidToIndividual.stamp≤x.lastReimbursementForOrderPlanYear.stamp &&
   x.drawn>0 && x.drawn≤x.available)

-- Protection of plan classification alone.
theorem reservist (x : ReserveAccount) (v : Bool) :
 reserveProtected x=some v ↔ x.ordered.valid ∧ x.lastReimbursementForOrderPlanYear.valid ∧
 x.paidToIndividual.valid ∧ (v=true ↔ x.reserveComponentOrder ∧
 (∀ n, x.daysIfFinite=some n → 179<n) ∧
 x.ordered.stamp≤x.paidToIndividual.stamp ∧
 x.paidToIndividual.stamp≤x.lastReimbursementForOrderPlanYear.stamp ∧
 0<x.drawn ∧ x.drawn≤x.available) := by
 cases h : x.daysIfFinite <;> simp [reserveProtected,sameAnswer v,h] <;> grind
def tour (days : Nat) : ReserveAccount :=
 ⟨true,some days,⟨2025,11,10⟩,⟨2026,2,28⟩,⟨2026,2,28⟩,100,250⟩
end TaxLaw.ExclusionLaw
