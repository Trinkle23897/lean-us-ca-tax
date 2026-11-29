import TaxLaw.InsuredHome
namespace TaxLaw.Rebuilding
open Lean
open California Disposition Conditional Quoted
set_option maxRecDepth 20000

def event (p : Policy) : Conversion :=
  ⟨.destroyed,p.destroyed,none,⟨2025,12,31⟩,none,
    p.federalDisasterAreaAndDamageFromThatEvent,false,false⟩

def lastDay (p : Policy) : Date :=
  if p.federalDisasterAreaAndDamageFromThatEvent then ⟨2029,12,31⟩ else ⟨2027,12,31⟩

theorem replacement_deadline (state : Bool) (p : Policy) :
    conversionWindow state (event p) = (p.destroyed.stamp,(lastDay p).stamp) := by
  cases h : p.federalDisasterAreaAndDamageFromThatEvent <;>
    simp [conversionWindow,event,replacementYears,lastDay,assistedWeather,condemned,taking,h,ISO.afterMonths]

def election1033 (state : Bool) (p : Policy) :=
  if state then p.timelyPermittedSeparateStateElection.getD p.elect1033 else p.elect1033

def similarToPool (p : Policy) (n : NewUse) :=
  n == .replacementHome || (n == .replacementContents && p.federalDisasterAreaAndDamageFromThatEvent)

-- Only one conversion, in dollars, no other positive gains.
-- Related-party inputs with unscheduled proceeds require review.
def acquired (state : Bool) (p : Policy) (buy : Purchase) : Bought :=
  ⟨buy.purchasedOrBuiltBy,buy.actualCost,buy.purchasedToReplaceCostBasis,false,
   similarToPool p buy.purpose,false,0,0,false,false,none,false,
   ⟨false,0,grossGain state p-relief state p,buy.acquiredFromRelated,
    buy.relatedAcquisitionFromUnrelatedWithinWindow⟩⟩

def accepts (state : Bool) (p : Policy) (b : Purchase) :=
  costEligible state (event p) (acquired state p b)

theorem enters_pool (state : Bool) (p : Policy) (b : Purchase) :
    accepts state p b ↔ b.purchasedToReplaceCostBasis ∧
      p.destroyed.stamp ≤ b.purchasedOrBuiltBy.stamp ∧
      b.purchasedOrBuiltBy.stamp ≤ (lastDay p).stamp ∧
      (b.purpose = .replacementHome ∨
        (b.purpose = .replacementContents ∧ p.federalDisasterAreaAndDamageFromThatEvent)) ∧
      (b.acquiredFromRelated = false ∨ grossGain state p-relief state p ≤ 100000 ∨
        b.relatedAcquisitionFromUnrelatedWithinWindow) := by
  unfold accepts costEligible
  have eq : boughtUnder (event p) (acquired state p b) = event p := rfl
  rw [eq,replacement_deadline]
  simp [similarUse,acquired,event,similarToPool,forbidden,restricted]
  grind

theorem related_limit (state : Bool) (p : Policy) (b : Purchase) :
    let r := b.acquiredFromRelated
    interpret (.implication relations) (some true) (given r) = implied r ∧
    (r → 100000 < grossGain state p-relief state p →
      accepts state p b → b.relatedAcquisitionFromUnrelatedWithinWindow) := by
  refine ⟨consequences relations (by decide) _,?_⟩
  rw [enters_pool]
  grind

def claim (state : Bool) (p : Policy) : MoneyEvent :=
  ⟨event p,pool p-relief state p,grossGain state p-relief state p,election1033 state p,
    p.reinvestment.map (acquired state p)⟩

structure Settlement where
  pooled : Accounting
  acceptedCosts : List Nat
  adjustedBasesInSameOrder : Shares
  deriving Repr, ToJson, DecidableEq

def settle (state : Bool) (p : Policy) : Settlement :=
  let t := moneyTerms state (claim state p)
  let a := proceeds (pool p) (grossGain state p) (relief state p)
    t.acceptedCosts.sum (election1033 state p)
  ⟨a,t.acceptedCosts,allocate t.acceptedCosts a.taxBasisOfQualifiedPurchases⟩

theorem conversion_ledger (state : Bool) (p : Policy) :
    let s := settle state p
    let t := moneyTerms state (claim state p)
    s.pooled.currentlyRecognized = t.recognized ∧
    s.pooled.deferred = t.deferred ∧
    s.pooled.homeExcluded+s.pooled.currentlyRecognized+s.pooled.deferred = grossGain state p ∧
    s.adjustedBasesInSameOrder.numerators.sum + t.deferred*s.adjustedBasesInSameOrder.denominator =
      t.acceptedCosts.sum*s.adjustedBasesInSameOrder.denominator := by
  obtain ⟨a,b⟩ := pool_range state p
  let t := moneyTerms state (claim state p)
  have eq := connects_money state (claim state p) (pool p) (grossGain state p) (relief state p) rfl rfl
  have h := section_order _ _ _ t.acceptedCosts.sum (election1033 state p) a b
  have k : (claim state p).gain ≤ (claim state p).totalRealized := by dsimp [claim]; omega
  have v := (new_bases t.acceptedCosts t.deferred (conversion_balance state _ k).2.1).2
  refine ⟨eq.1,eq.2,h.2.1,?_⟩
  have same : (settle state p).pooled.taxBasisOfQualifiedPurchases = t.acceptedCosts.sum-t.deferred := by
    rw [←eq.2]; rfl
  change (allocate t.acceptedCosts (settle state p).pooled.taxBasisOfQualifiedPurchases).numerators.sum +
    t.deferred* (allocate t.acceptedCosts (settle state p).pooled.taxBasisOfQualifiedPurchases).denominator =
    t.acceptedCosts.sum*(allocate t.acceptedCosts (settle state p).pooled.taxBasisOfQualifiedPurchases).denominator
  rw [same]
  exact v
end TaxLaw.Rebuilding
