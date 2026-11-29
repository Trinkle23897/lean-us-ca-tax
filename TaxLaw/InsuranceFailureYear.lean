import TaxLaw.DistributionsBeforeChange
namespace TaxLaw.DefinitionLaw
open Lean
structure FailureYear where
 priorNetSurrender : Nat
 endingNetSurrender : Nat
 uniformCostFiveYearAgeBand : Nat
 statedMortalityCharge : Option Nat
 amountPaid7702f1 : Nat
 deriving Repr,ToJson,FromJson
def costThisYear (x : FailureYear) :=
 let c:=x.uniformCostFiveYearAgeBand
 min c (x.statedMortalityCharge.getD c)
def policyEarning (x : FailureYear) :=
 Conform.incomeOnFailure ((x.endingNetSurrender:Int)-x.priorNetSurrender)
   x.uniformCostFiveYearAgeBand x.statedMortalityCharge x.amountPaid7702f1 0 false
theorem earning_only_excess (x : FailureYear) :
 policyEarning x=x.endingNetSurrender+costThisYear x-(x.priorNetSurrender+x.amountPaid7702f1) := by
 simp only [policyEarning,Conform.incomeOnFailure,costThisYear, Bool.false_eq_true,ite_false, Nat.add_zero]
 omega
structure LossOfStatus where
  testNow : Lifetime
  current : FailureYear
  firstCeasedDuringThisYear : Bool
  allPriorTaxYears : List FailureYear
  deathProceedsAndNetValueAtDeath : Option (Nat × Nat)
  factsAndEarlierYearsEstablished : Bool
  deriving Repr,ToJson,FromJson
structure Consequences where
  stillInsuranceForFederalTax : Bool
  includeOrdinaryThisYear : Nat
  treatedDeathBenefitFor101AndSubtitleB : Option Nat
  deriving Repr,DecidableEq,ToJson
def onFailure (x : LossOfStatus) : Option Consequences := do
  let p ← lifeAt x.testNow
  if p.qualifies || !x.factsAndEarlierYearsEstablished ||
     !(x.testNow.contract==.localLife || x.testNow.contract==.localEndowment) then none else
   let earlier:=if x.firstCeasedDuringThisYear then (x.allPriorTaxYears.map policyEarning).sum else 0
   some ⟨true,policyEarning x.current+earlier,x.deathProceedsAndNetValueAtDeath.map
                (fun h => Conform.failureDeath h.1 h.2)⟩
theorem no_recapture_twice (x : LossOfStatus) (v : Consequences) :
 onFailure x=some v ↔ (∃ p,MustCount x.testNow p ∧ ¬p.qualifies) ∧
  (x.testNow.contract=.localLife ∨ x.testNow.contract=.localEndowment) ∧
  x.factsAndEarlierYearsEstablished ∧ v.stillInsuranceForFederalTax ∧
  v.includeOrdinaryThisYear=policyEarning x.current+
      (if x.firstCeasedDuringThisYear then (x.allPriorTaxYears.map policyEarning).sum else 0) ∧
  v.treatedDeathBenefitFor101AndSubtitleB=x.deathProceedsAndNetValueAtDeath.map (fun t => t.1-t.2) := by
 cases v
 simp only [←required_times]
 cases s:lifeAt x.testNow <;>simp [onFailure,s,Conform.failureDeath];grind
def ceased (first : Bool) : LossOfStatus :=
 let h : Lifetime:= { (testedLife 85000) with
     issued:=⟨2024,6,15⟩,
     historyToRelevantDate:=[⟨45,2,100000,95000,85000,150000,120000,214999,85000,110000⟩]}
 ⟨h,⟨95000,100000,2200,some 1500,5000⟩,first,
   [⟨0,95000,2000,some 1200,80000⟩],some (214999,100000),true⟩
end TaxLaw.DefinitionLaw
