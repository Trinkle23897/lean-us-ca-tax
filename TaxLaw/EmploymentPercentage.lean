import TaxLaw.EmploymentAreaTests
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives

inductive WageRule where
 | geographic | designatedPilot | industrial
 deriving Repr,ToJson,FromJson

structure WorkCost where
  rule : WageRule
  meetsStartingAndTargetTests : Bool
  withholdingAndWithinSixtyMonths : Bool
  rateCents : Nat
  eligibleHours : Nat
  deriving Repr,ToJson,FromJson

def priceOfJob (x : WorkCost) :=
  let clipped := match x.rule with
    | .designatedPilot => min 5775 x.rateCents-1000
    | .industrial => wageBand true x.rateCents
    | .geographic => wageBand false x.rateCents
  if x.meetsStartingAndTargetTests && x.withholdingAndWithinSixtyMonths then clipped*x.eligibleHours else 0

def wageFloor : WageRule → Nat
 | .designatedPilot => 1000 | .industrial => 1650 | .geographic => 2475

theorem wages_within_band (x : WorkCost) (v : Nat) :
   some (priceOfJob x)=some v ↔
     Rules.Clauses (x.meetsStartingAndTargetTests ∧ x.withholdingAndWithinSixtyMonths)
        (x.rateCents≤wageFloor x.rule) 0
        ((min 5775 x.rateCents-wageFloor x.rule)*x.eligibleHours) 0 v := by
  have pricing : priceOfJob x =
      if x.meetsStartingAndTargetTests && x.withholdingAndWithinSixtyMonths then
       (min 5775 x.rateCents-wageFloor x.rule)*x.eligibleHours else 0 := by
    unfold priceOfJob
    cases x.rule <;> rfl
  by_cases h : x.rateCents≤wageFloor x.rule
  · have z : min 5775 x.rateCents-wageFloor x.rule = 0 := by omega
    simp [pricing,h,Rules.Clauses,z];grind
  · simp [pricing,h,Rules.Clauses];grind

def includedJobs (x : NewJobs) :=
  if allowableBusiness x.category x.previousCAReceiptsNet x.movedWithoutComparableOffers
  then x.tcrHires.filter (qualifiesNEC (x.category==.industrial)) else []

def jobAward (x : NewJobs) : Option Increased := if jobBasis x then some (increased x) else none

theorem credit_of_net_increase (x : NewJobs) (v : Increased) :
    jobAward x=some v ↔ jobBasis x ∧
     v.qualifiedEmployees=(includedJobs x).length ∧
     v.netFTE10000=DRD.ratio 10000 26000 (unitsFT x.currentYear-unitsFT x.baseYear) ∧
     v.applicableBP=(if v.qualifiedEmployees=0 then 0
                     else min (DRD.ratio 1 v.qualifiedEmployees v.netFTE10000) 10000) ∧
     v.preliminary=DRD.ratio 35 10000 ((includedJobs x).map (newCents (x.category==.industrial))).sum ∧
     v.credit=grant (DRD.ratio v.applicableBP 10000 v.preliminary) (some 5) := by
  unfold jobAward
  by_cases h : jobBasis x
  · simp only [h,ite_true,Option.some.injEq,true_and]
    constructor
    · rintro rfl
      simp [increased,percentage,Nat.min_comm,includedJobs]
    · cases v
      dsimp only
      rintro ⟨a,b,c,d,e⟩
      rw [e,d,c,b,a]
      simp [increased,percentage,Nat.min_comm,includedJobs]
  · simp [h]

def avoidRecapture : Termination → Prop
 | .disability recovered offered => recovered → offered
 | .replaced moreWorkers moreHours => moreWorkers ∧ moreHours
 | .changedForm continues substantial => continues ∧ substantial
 | .voluntary | .misconduct | .substantialReduction | .seasonalRehire => True
 | .other => False

def terminationTax (q : Separation) : Nat × Nat := (additionalTax q,0)

theorem disallow_offset_against_recapture (q : Separation) (v : Nat × Nat) :
    some (terminationTax q)=some v ↔
      v.2=0 ∧
      Rules.Clauses (q.serviceMonthsCompleted<36) (avoidRecapture q.event)
         0 q.totalAttributedAllowedIncludingThisYear 0 v.1 := by
   have waived : jobException q.event ↔ avoidRecapture q.event := by
      cases q.event <;> simp [jobException,avoidRecapture] <;> grind
   cases v
   simp [terminationTax,additionalTax,Rules.Clauses,←waived];grind
end TaxLaw.StateCreditLaw
