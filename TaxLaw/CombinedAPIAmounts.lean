import TaxLaw.ManagementInterest
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
open Markets (Fraction)
def thirdParty (x : Bool × Bool × Bool) := x.1 && !x.2.1 && !x.2.2
theorem never_rendered (q : Bool × Bool × Bool) (v : Bool) :
 some (thirdParty q)=some v ↔ (v=true ↔ q.1 ∧ ¬q.2.1 ∧ ¬q.2.2) := by
 cases v <;>simp [thirdParty] <;>grind

structure LookThrough where
 apiDisposedOverThree : Bool
 portfolioForThirdParty : Bool
 avoidancePurpose : Bool
 unrelatedNonServiceCommitment : Fraction
 atMostThreeFromCommitment : Bool
 wouldAllocateGainOnAssetsHeldAtMostThree : Nat
 deriving Repr,FromJson,ToJson
def shortAfterContribution (x : LookThrough) :=
 x.atMostThreeFromCommitment && 20*x.unrelatedNonServiceCommitment.owned≥x.unrelatedNonServiceCommitment.total
def ground (x : LookThrough) :=
 x.apiDisposedOverThree && x.portfolioForThirdParty && (x.avoidancePurpose || shortAfterContribution x)
def through (x : LookThrough) :=
 if x.unrelatedNonServiceCommitment.valid then
   some (if ground x then x.wouldAllocateGainOnAssetsHeldAtMostThree else 0)
 else none
theorem after_five_percent (x : LookThrough) (v : Nat) :
 through x=some v ↔ x.unrelatedNonServiceCommitment.valid ∧
   v=if x.apiDisposedOverThree ∧ x.portfolioForThirdParty ∧
     (x.avoidancePurpose ∨ x.atMostThreeFromCommitment ∧
      x.unrelatedNonServiceCommitment.total≤20*x.unrelatedNonServiceCommitment.owned)
      then x.wouldAllocateGainOnAssetsHeldAtMostThree else 0 := by
 simp [through,ground,shortAfterContribution];grind

inductive Source where
 | shareOrDistribution | disposition | section1231 | section1256 | qualifiedDividend | independentTerm | qualifyingCapitalPortion
 deriving DecidableEq,Repr,FromJson,ToJson
def itemAPI (k : Source) := k==.shareOrDistribution || k==.disposition
/-- A single asset or single uniform API holding period. For a
    distributive share use the asset's period, never the fund's. -/
structure Amount where
 source : Source
 gain : Int
 first : Date
 last : Date
 adjustedPeriodAndCharacterConfirmed : Bool
 lookThroughReductionIfOverThree : Nat
 deriving Repr,ToJson,FromJson
def exceeds (q : Amount) (y : Nat) := decide (q.last.stamp>q.first.stamp+10000*y)
def good (q : Amount) :=
 q.adjustedPeriodAndCharacterConfirmed && q.first.valid && q.last.valid2025 &&
 q.first.stamp≤q.last.stamp && !(q.first.month==2 && q.first.day==29) &&
 (q.lookThroughReductionIfOverThree==0 || itemAPI q.source && exceeds q 3)
def amount (q : Amount) (n : Nat) :=
 if itemAPI q.source && exceeds q n then q.gain-(if n==3 then q.lookThroughReductionIfOverThree else 0:Nat) else 0

def totals (xs : List Amount) (years : Nat) := (xs.map (amount · years)).sum
def shift (one threeYr : Int) := one.toNat-threeYr.toNat
def worksheet (ca : Bool) (xs : List Amount) :=
 let a:=totals xs 1
 let b:=totals xs 3
 if xs.all good then some (a,b,if ca then 0 else shift a b) else none
theorem both_before_floors (ca : Bool) (xs : List Amount) (v : Int × Int × Nat) :
 worksheet ca xs=some v ↔ (∀ x∈xs,good x) ∧
 v.1=totals xs 1 ∧ v.2.1=totals xs 3 ∧
 v.2.2=(if ca then 0 else (v.1-max 0 v.2.1).toNat) ∧
 v.2.2≤v.1.toNat := by
 rcases v with ⟨a,b,c⟩
 have h:∀ (p q:Int),shift p q=(p-max 0 q).toNat ∧ shift p q≤p.toNat:=by
   intro p q; unfold shift;omega
 simp [worksheet];grind
theorem no_special_items (x : Amount) (h : x.source≠.shareOrDistribution ∧ x.source≠.disposition)
 (xs : List Amount) (y : Nat) : totals (x::xs) y = totals xs y := by
 simp [totals,amount,itemAPI,h]

def apiItem (kind : Source) (g : Int) (y : Nat) : Amount :=
 ⟨kind,g,⟨2025-y,3,5⟩,⟨2025,3,5⟩,true,0⟩
def twoAssets := [apiItem .shareOrDistribution 20 2,apiItem .shareOrDistribution 40 5]
def distributionAndAPI := [apiItem .disposition 100 4,apiItem .disposition 300 2]
theorem regulatory_examples :
 worksheet false twoAssets=some (60,40,20) ∧
 worksheet false distributionAndAPI=some (400,100,300) ∧
 worksheet false ((apiItem .shareOrDistribution (-80) 6)::twoAssets)=some (-20,-40,0) := by decide +kernel
end TaxLaw.StockExclusionLaw
