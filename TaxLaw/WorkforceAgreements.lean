import TaxLaw.CollegeAccessPool
import TaxLaw.HiringCredits
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives

structure Corrections where
  directorAgreement2717 : Bool
  wagesEachPrisonerInProgram : List Nat
  certifiedActiveParticipant : Bool
  deriving Repr,ToJson,FromJson

structure PrisonPay where
  tenthsOfDollar : Nat
  creditOnReturn : Nat
  includeEmployerAndFederalIdInAnnualList : Bool
  deriving Repr,ToJson,DecidableEq

def venture (x : Corrections) : PrisonPay :=
  let wages := if x.directorAgreement2717 then x.wagesEachPrisonerInProgram else []
  ⟨wages.sum,(annualJointReport ⟨x.directorAgreement2717,wages⟩).1,x.certifiedActiveParticipant⟩

theorem agreement_or_list (x : Corrections) (v : PrisonPay) :
    some (venture x)=some v ↔
      v.includeEmployerAndFederalIdInAnnualList=x.certifiedActiveParticipant ∧
      v.tenthsOfDollar=(if x.directorAgreement2717 then x.wagesEachPrisonerInProgram.sum else 0) ∧
      10*v.creditOnReturn≤v.tenthsOfDollar+5 ∧ v.tenthsOfDollar+5<10*(v.creditOnReturn+1) := by
  cases v
  cases h : x.directorAgreement2717 <;> simp [venture,h,annualJointReport,DRD.ratio] <;> grind

inductive WorkerBudget where
  | unknown | ordinary | specified (rateBP creditCap : Nat)
  deriving Repr,ToJson,FromJson

structure UnionClaim where
  taxYear : Nat
  exempt23701a : Bool
  representsEmployeesInState : Bool
  validElection : Bool
  freeOfEmployerInterferenceAndImproperSupport : Bool
  representedAndPays : Bool
  withheldWages : Bool
  inHomeProvider : Bool
  waiverPersonalCare : Bool
  paidDuesOrEquivalent : Nat
  budget : WorkerBudget
  indexedLimit : Nat
  tax : Nat
  otherDue : Nat
  refundAppropriated : Bool
  deriving Repr,ToJson,FromJson

def asMember (x : UnionClaim) : Member :=
   let cap := match x.budget with
   | .ordinary => some (0,0)
   | .unknown => none
   | .specified rate limit => some (rate,limit)
   ⟨x.taxYear, x.exempt23701a && x.representsEmployeesInState && x.validElection &&
      x.freeOfEmployerInterferenceAndImproperSupport,x.representedAndPays,
      x.withheldWages || x.inHomeProvider || x.waiverPersonalCare,x.paidDuesOrEquivalent,
      cap,if x.taxYear=2024 then 100 else x.indexedLimit,x.tax,x.otherDue,x.refundAppropriated⟩

def memberClaim (x : UnionClaim) : Option (Nat × Nat × Nat × Nat) :=
  if eligibleMember (asMember x) then dues (asMember x) else some (0,0,0,0)

def represented (x : UnionClaim) : Prop :=
   2024≤x.taxYear ∧ x.exempt23701a ∧ x.representsEmployeesInState ∧ x.validElection ∧
   x.freeOfEmployerInterferenceAndImproperSupport ∧ x.representedAndPays ∧
     (x.withheldWages ∨ x.inHomeProvider ∨ x.waiverPersonalCare)

def refundOrder (x : UnionClaim) (v : Nat × Nat × Nat × Nat) (n : Nat) : Prop :=
   v.1=min n x.tax ∧ v.2.1=min (n-v.1) x.otherDue ∧
   v.1+v.2.1+v.2.2.1+v.2.2.2=n ∧
   (if x.refundAppropriated then v.2.2.2=0 else v.2.2.1=0)

theorem dues_with_appropriation (x : UnionClaim) (v : Nat × Nat × Nat × Nat) :
    memberClaim x=some v ↔
    ((¬represented x ∨ x.budget=.ordinary) ∧ v=(0,0,0,0)) ∨
    (represented x ∧ ∃ bp cap, x.budget=.specified bp cap ∧
     cap≤(if x.taxYear=2024 then 100 else x.indexedLimit) ∧
     refundOrder x v (max (DRD.ratio bp 10000 x.paidDuesOrEquivalent)
       (min x.paidDuesOrEquivalent cap))) := by
  have ok : eligibleMember (asMember x) ↔ represented x := by
    simp [eligibleMember,asMember,represented,and_assoc,or_assoc];grind
  obtain ⟨u,a,b,c⟩:=v
  by_cases h : represented x
  · rw [memberClaim,ite_eq_left (ok.mpr h)]
    cases q : x.budget <;>
      simp [q,h,asMember,dues,Bind.bind,Option.bind,refundOrder] <;>
      cases x.refundAppropriated <;> simp [DRD.ratio] <;> grind
  · rw [memberClaim,ite_eq_right (mt ok.mp h)]
    simp [h]; omega

/-- 19542 disclosure exception for count and aggregate claimed on
    returns in the most recent available year, per Govt. Code 9795. -/
structure DuesRecord where
  calendarYear : Nat
  stillInEffect : Bool
  otherEligibleDues : Nat
  overlapTakenIntoAccount : Nat
  deriving Repr,ToJson,FromJson

def unionAncillary (x : DuesRecord) : Option (Bool × Nat) :=
  if x.otherEligibleDues < x.overlapTakenIntoAccount then none
  else some (x.stillInEffect && x.calendarYear≥2026, x.otherEligibleDues-x.overlapTakenIntoAccount)

theorem report_and_exclusive_amount (x : DuesRecord) (v : Bool × Nat) :
    unionAncillary x=some v ↔
     (v.1 ↔ 2026≤x.calendarYear ∧ x.stillInEffect) ∧ v.2+x.overlapTakenIntoAccount=x.otherEligibleDues := by
   cases v; simp [unionAncillary]; grind

def duesExample (schedule : WorkerBudget) (funded : Bool) : UnionClaim :=
  ⟨2025,true,true,true,true,true,false,true,false,620,schedule,103,55,9,funded⟩
end TaxLaw.StateCreditLaw
