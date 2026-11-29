import TaxLaw.GuidelineAssumptions
namespace TaxLaw.DefinitionLaw
open Lean
structure DeathIncrease where
 totalInitialSameContractOwner : Nat
 maximumOnThisContract : Nat
 priorYearEndAmount : Nat
 predeterminedFixedAnnual : Bool
 forBurialOrPrearrangedFuneral : Bool
 promisedIncrease : Nat
 neededToKeepDeathMinusCashFromDecreasing : Nat
 meetsCVATUsingLevelReserveThroughAtLeast95 : Bool
 deriving Repr,ToJson,FromJson
def exceptionBurial (p : DeathIncrease) :=
 p.totalInitialSameContractOwner≤5000 && p.maximumOnThisContract≤25000 &&
 p.predeterminedFixedAnnual && p.forBurialOrPrearrangedFuneral &&
 (10*p.promisedIncrease≤p.totalInitialSameContractOwner ||
  25*p.promisedIncrease≤2*p.priorYearEndAmount)
structure AmountConsidered where
 guidelineSingle : Nat
 guidelineLevel : Nat
 accumulatedValue : Nat
 accumulatedWithoutBurialOption : Nat
 deriving Repr,DecidableEq,ToJson
def permissible (p : DeathIncrease) : AmountConsidered :=
 let level:=min p.promisedIncrease p.neededToKeepDeathMinusCashFromDecreasing
 let ordinary:=if p.meetsCVATUsingLevelReserveThroughAtLeast95 then level else 0
 ⟨0,level,if exceptionBurial p then p.promisedIncrease else ordinary,ordinary⟩
def Burial (p : DeathIncrease) :=
 p.totalInitialSameContractOwner≤5000 ∧ p.maximumOnThisContract≤25000 ∧ p.predeterminedFixedAnnual ∧
 p.forBurialOrPrearrangedFuneral ∧ (100*p.promisedIncrease≤10*p.totalInitialSameContractOwner ∨
                                  100*p.promisedIncrease≤8*p.priorYearEndAmount)
theorem no_increase_except_these (p : DeathIncrease) (v : AmountConsidered) :
 some (permissible p)=some v ↔ v.guidelineSingle=0 ∧
  v.guidelineLevel=min p.promisedIncrease p.neededToKeepDeathMinusCashFromDecreasing ∧
  v.accumulatedWithoutBurialOption=(if p.meetsCVATUsingLevelReserveThroughAtLeast95 then v.guidelineLevel else 0) ∧
  (Burial p → v.accumulatedValue=p.promisedIncrease) ∧
  (¬Burial p → v.accumulatedValue=v.accumulatedWithoutBurialOption) := by
 have h : exceptionBurial p=true ↔ Burial p := by simp [exceptionBurial,Burial,and_assoc]; omega
 cases v;unfold permissible;grind
inductive AddOn where
 | guaranteedInsurability | accidentalDeathOrDisability | familyTerm | disabilityWaiver | byRegulation
 | nonqualifying (prefunded : Bool)
 deriving Repr,DecidableEq,ToJson,FromJson
def chargeAsBenefit : AddOn → Bool × Bool
 | .nonqualifying p => (false,!p)
 | _ => (true,false)
theorem count_charge_exclude_premium (x : AddOn) (v : Bool × Bool) :
 some (chargeAsBenefit x)=some v ↔
  (v.1=true ↔ x∈[.guaranteedInsurability,.accidentalDeathOrDisability,.familyTerm,.disabilityWaiver,.byRegulation]) ∧
  (v.2=true ↔ x=.nonqualifying false) := by
 rcases v with ⟨s,t⟩
 cases t <;> cases x <;>simp [chargeAsBenefit] <;>grind
def funeralPlan (increment : Nat) : DeathIncrease :=
 ⟨5000,25000,5800,true,true,increment,0,false⟩
end TaxLaw.DefinitionLaw
