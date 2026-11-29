import TaxLaw.AccountingForForeignPlans
import TaxLaw.DeferredPlans
namespace TaxLaw.RetirementLaw
open Lean
open Accounts (Participant457 Maximum)

def maximum457 (q : Participant457) :=
  if Accounts.properPlan q then some (Accounts.maximum q) else none

def BothLimits457 (p : Participant457) (v : Maximum) :=
  Accounts.properPlan p ∧ v.normal = min 23500 p.includibleCompensation ∧
    (v.withUnused = if p.finalThreeBeforeNormalAndPlanAllows then
       min (2*23500) (v.normal+p.substantiatedUnusedCapacity) else v.normal) ∧
    v.withAge = min p.includibleCompensation (v.normal + Accounts.ageMore p) ∧
    (v.largerLimit = v.withAge ∨ v.largerLimit = v.withUnused) ∧
    v.withAge ≤ v.largerLimit ∧ v.withUnused ≤ v.largerLimit ∧
    v.chosenRothSupportedLimit = max v.withUnused (min v.withAge (v.normal+p.selectedRoth))

/-- The last field describes the supported Roth mix in Accounts.save.
    It is distinct from the limit and from the 2024–25 administrative
    transition in IRS Notice 2023-62. -/
theorem greater_of_two_catchups (q : Participant457) (v : Maximum) :
    maximum457 q = some v ↔ BothLimits457 q v := by
  constructor
  · intro h
    simp [maximum457] at h
    obtain ⟨ok,rfl⟩ := h
    exact ⟨ok,rfl,rfl,rfl,(Accounts.no_stacking q).2,Nat.le_max_right ..,Nat.le_max_left ..,rfl⟩
  · obtain ⟨b,s,a,big,r⟩ := v
    rintro ⟨ok,hb,hs,ha,choice,la,ls,hr⟩
    change b = Accounts.general457 q at hb
    have same : big = max s a := by dsimp at choice la ls; omega
    subst big
    subst b
    change s = Accounts.special457 q at hs
    change a = min _ (Accounts.general457 q+Accounts.ageMore q) at ha
    change r = max s (min a (Accounts.general457 q+q.selectedRoth)) at hr
    subst r; subst s; subst a
    simp only [maximum457,ok,↓reduceIte];rfl

def payments457 (q : Bool × Nat × Nat) :=
  Accounts.distributed457 q.1 q.2.1 q.2.2

theorem paid_or_available (q : Bool × Nat × Nat) (v : Nat) :
    some (payments457 q) = some v ↔
      (q.1 ∧ v = q.2.1) ∨ (¬q.1 ∧ v = q.2.1+q.2.2) := by
  simp [payments457,Accounts.distributed457]
  grind

/-- §457A(b) and Notice 2009-8 Q&As 9,11. The foreign-tax test
    is established independently. A zero gross-income year needs
    a separate analysis. -/
structure ForeignSponsor where
  corporationRatherThanPartnership : Bool
  grossIncomeUnderApplicableNotice : Nat
  nonTreatyExemptECIOrAllocationToEligiblePersons : Nat
  corporationMeetsComprehensiveTaxTest : Bool
  deriving Repr, ToJson, FromJson

def nonqualifiedEntity (p : ForeignSponsor) : Option Bool :=
  let all := p.grossIncomeUnderApplicableNotice
  let good := p.nonTreatyExemptECIOrAllocationToEligiblePersons
  if all = 0 || good > all then none
  else some (good*5 < all*4 && !(p.corporationRatherThanPartnership && p.corporationMeetsComprehensiveTaxTest))

theorem effectively_connected_or_taxed (p : ForeignSponsor) (v : Bool) :
    nonqualifiedEntity p = some v ↔
      p.nonTreatyExemptECIOrAllocationToEligiblePersons ≤ p.grossIncomeUnderApplicableNotice ∧
      0 < p.grossIncomeUnderApplicableNotice ∧
      (v = false ↔ (p.corporationRatherThanPartnership ∧ p.corporationMeetsComprehensiveTaxTest) ∨
         100*p.nonTreatyExemptECIOrAllocationToEligiblePersons ≥ 80*p.grossIncomeUnderApplicableNotice) := by
  cases v <;> simp [nonqualifiedEntity] <;> grind

def comprehensive (z : Bool × Bool) := z.1 || z.2
theorem treaty_or_demonstration (z : Bool × Bool) (v : Bool) :
    some (comprehensive z) = some v ↔ (v = false ↔ ¬z.1 ∧ ¬z.2) := by
  cases v <;> simp [comprehensive]; grind

structure GainAsset where
  solelyDeterminedByGain : Bool
  authorizedByApplicableRegulation : Bool
  singleAssetNotFund : Bool
  acquiredDirectlyByFund : Bool
  activeManagementByFundOrRelated : Bool
  substantiallyAllOtherGainAllocatedToInvestors : Bool
  deriving Repr, ToJson, FromJson

def untilSale (p : GainAsset) :=
  p.solelyDeterminedByGain && p.authorizedByApplicableRegulation && p.singleAssetNotFund &&
    p.acquiredDirectlyByFund && !p.activeManagementByFundOrRelated && p.substantiallyAllOtherGainAllocatedToInvestors

theorem need_regulation_and_passive_asset (p : GainAsset) (v : Bool) :
    some (untilSale p) = some v ↔
    (v ↔ p.authorizedByApplicableRegulation ∧ p.solelyDeterminedByGain ∧
         p.singleAssetNotFund ∧ p.acquiredDirectlyByFund ∧
         p.substantiallyAllOtherGainAllocatedToInvestors ∧ ¬p.activeManagementByFundOrRelated) := by
  cases v <;> simp [untilSale] <;> grind
end TaxLaw.RetirementLaw
