import TaxLaw.AllocationOfItems
import TaxLaw.PartnerAssets
import TaxLaw.OpeningBusiness
namespace TaxLaw.MembersLaw
open Lean
open FirmPartner
deriving instance Repr,ToJson,FromJson for FirmPartner.InterestBasis, Improvement.Form

theorem basis_both_ways (x : InterestBasis) (v : Nat × Nat × Nat) :
    some (lossResult x) = some v ↔
    v.1 = min (available x) x.lossesIncludingLimitedCharityAndForeignTax + x.appreciationCharityExcess ∧
    v.1 + v.2.1 = x.lossesIncludingLimitedCharityAndForeignTax + x.appreciationCharityExcess ∧
    v.1 + v.2.2 = available x + x.appreciationCharityExcess := by
  rcases v with ⟨_,_,_⟩;simp [lossResult];omega

def payDown (units basis deduction : Nat) := min (DRD.ratio units 10000 basis) deduction
def regulatedBasis (q : Bool × Bool × Nat × Nat) : Option Nat :=
  if q.1 && q.2.1 && q.2.2.1 ≤ 10000 then some (DRD.ratio q.2.2.1 10000 q.2.2.2) else none
theorem proportion_on_end (q : Bool × Bool × Nat × Nat) (v : Nat) :
    regulatedBasis q = some v ↔ q.1 ∧ q.2.1 ∧ q.2.2.1 ≤ 10000 ∧
      v = DRD.ratio q.2.2.1 10000 q.2.2.2 := by
  simp [regulatedBasis];grind

structure InitialCost where
  qualifyingFacts : Improvement.Form
  liquidated : Bool
  section165AllowableForDeferredDollars : Nat
  deriving Repr,ToJson,FromJson
structure Formation where
  deductionInOpeningYear : Nat
  ratableCumulative : Nat
  earlyLiquidationLoss : Nat
  remainingUnrecovered : Nat
  deriving Repr,DecidableEq,ToJson

def costWriteoff (q : InitialCost) :=
  let s := q.qualifyingFacts
  if Improvement.creation s && Improvement.validPeriod false s then
    let (now,rest,left) := Improvement.start s.cost 180 s.activeMonths
    let more := if q.liquidated && s.activeMonths < 180 then min left q.section165AllowableForDeferredDollars else 0
    Formation.mk now rest more (left-more)
  else ⟨0,0,0,s.cost⟩

def formation (q : InitialCost) :=
  let s := q.qualifyingFacts
  if (s.timelyElected && s.chosenAndRetainedMonths != 180) || (q.liquidated && s.activeMonths == 0)
    then none else some (costWriteoff q)

theorem cost_parts (q : InitialCost) :
    let v := costWriteoff q
    v.deductionInOpeningYear + v.ratableCumulative + v.earlyLiquidationLoss +
      v.remainingUnrecovered = q.qualifyingFacts.cost ∧
    (q.qualifyingFacts.syndicationOrSaleOfShares → v.remainingUnrecovered = q.qualifyingFacts.cost) := by
  simp only [costWriteoff]
  split
  · rename_i h
    have k : ¬q.qualifyingFacts.syndicationOrSaleOfShares := by
      simp only [Improvement.creation,Bool.and_eq_true,Bool.not_eq_true'] at h
      grind
    simp only [Improvement.start,Research.recognized,Improvement.initial]
    grind
  · simp

theorem cost_election (q : InitialCost) (v : Formation) :
    formation q = some v ↔
    (q.qualifyingFacts.timelyElected → q.qualifyingFacts.chosenAndRetainedMonths=180) ∧
    (q.liquidated → q.qualifyingFacts.activeMonths>0) ∧ v=costWriteoff q ∧
    v.deductionInOpeningYear + v.ratableCumulative + v.earlyLiquidationLoss +
      v.remainingUnrecovered = q.qualifyingFacts.cost ∧
    (q.qualifyingFacts.syndicationOrSaleOfShares → v.remainingUnrecovered = q.qualifyingFacts.cost) := by
  have h := cost_parts q
  unfold formation; grind

def contributionBasis : InterestBasis :=
  ⟨2000,1800,2800,500,3500,600,payDown 2500 1600 900,4000,1600⟩
def firstCosts (sale : Bool) : InitialCost :=
  ⟨⟨true,true,true,sale,54000,true,180,8⟩,true,18000⟩
end TaxLaw.MembersLaw
