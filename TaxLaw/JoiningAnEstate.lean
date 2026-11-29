import TaxLaw.YearEndsForBeneficiaries
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)

/-- §645(a),(b)(1),(c). The executor input distinguishes a
    refusal from the absence of an executor. Subsequent appointment
    and a replacement Form 8855 require a new determination. -/
structure JointElection where
  ownedAtDeathByGrantorPower676Ignoring672e : Bool
  executorIfOneConsents : Option Bool
  trusteeConsents : Bool
  filed8855 : Option Date
  firstReturnDueIncludingExtensions : Date
  deriving Repr, ToJson, FromJson

structure EstateChoice where
  federal : Bool
  state : Bool
  mayWithdraw : Bool
  mayElectCaliforniaAlone : Bool
  deriving DecidableEq, Repr, ToJson

def mergeChoice (s : JointElection) : Option EstateChoice :=
  if !(s.firstReturnDueIncludingExtensions.valid && s.filed8855.all Date.valid) then none
  else
    let join := s.ownedAtDeathByGrantorPower676Ignoring672e && s.executorIfOneConsents.getD true &&
                 s.trusteeConsents && s.filed8855.any (fun f => f.stamp ≤ s.firstReturnDueIncludingExtensions.stamp)
    some ⟨join,join,false,false⟩

def Together (s : JointElection) :=
    s.ownedAtDeathByGrantorPower676Ignoring672e ∧ s.executorIfOneConsents ≠ some false ∧
    s.trusteeConsents ∧ ∃ f, s.filed8855=some f ∧ f.stamp ≤ s.firstReturnDueIncludingExtensions.stamp

theorem same_irrevocable_election (s : JointElection) (v : EstateChoice) :
    mergeChoice s=some v ↔
      s.firstReturnDueIncludingExtensions.valid ∧ s.filed8855.all Date.valid ∧
      (v.federal ↔ Together s) ∧ v.state=v.federal ∧ ¬v.mayWithdraw ∧ ¬v.mayElectCaliforniaAlone := by
  have h : s.executorIfOneConsents.getD true ↔ s.executorIfOneConsents ≠ some false := by
    cases s.executorIfOneConsents <;> simp
  cases v
  cases d : s.filed8855 <;> simp [mergeChoice,Together,d] <;> grind

def executorFree : JointElection :=
  ⟨true,none,true,some ⟨2025,10,15⟩,⟨2025,10,15⟩⟩

theorem deadline_and_consent :
    mergeChoice executorFree=some ⟨true,true,false,false⟩ ∧
    mergeChoice {executorFree with executorIfOneConsents:=some false}=some ⟨false,false,false,false⟩ ∧
    mergeChoice {executorFree with filed8855:=some ⟨2025,10,16⟩}=some ⟨false,false,false,false⟩ := by
  decide +kernel
end TaxLaw.FiduciaryLaw
