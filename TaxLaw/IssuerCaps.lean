import TaxLaw.InheritedSale
import TaxLaw.StockReading
namespace TaxLaw.Norms
open Lean
open QSBS
def sharedExclusion : Norms.Rule :=
  ⟨.inCase,"any joint return",.plain,"the amount of gain taken into account under subsection (a)",.shallLaw,"be allocated equally between the spouses for purposes of applying this subsection to subsequent taxable years"⟩
def basisLimit : Norms.Rule :=
  ⟨.purposes,"subparagraph (B)",.plain,"the adjusted basis of any stock",.shallLaw,"be determined without regard to any addition to basis after the date on which such stock was originally issued"⟩
def olderRate : Norms.Rule :=
  ⟨.inCase,"any stock which would be described in the preceding sentence (but for this sentence)",.plain,"the acquisition date for purposes of this subsection",.shallLaw,"be the first day on which such stock was held by the taxpayer determined after the application of section 1223"⟩
def gainRule : Norms.Rule :=
  ⟨.plain,"",.plain,"Section 1202 of the Internal Revenue Code, relating to 50-percent exclusion for gain from certain small business stock,",.doesNotApply,"apply"⟩
def replacementRule : Norms.Rule :=
  ⟨.plain,"",.plain,"Section 1045 of the Internal Revenue Code, relating to rollover of gain from qualified small business stock to another qualified small business stock,",.shallNotLaw,"apply"⟩
def notOrdinary : Norms.Rule :=
  ⟨.plain,"",.plain,"This section",.shallNotLaw,"apply to any gain which is treated as ordinary income for purposes of this title"⟩
def reduceNextBasis : Norms.Rule :=
  ⟨.ifLead,"gain from any sale is not recognized by reason of subsection (a)",.plain,"such gain",.shallLaw,"be applied to reduce (in the order acquired) the basis for determining gain or loss of any qualified small business stock which is purchased by the taxpayer during the 60-day period described in subsection (a)"⟩
-- Historical gain already taken into account under §1202(a), before
-- applying the exclusion percentage, for this issuer only. Doubled
-- dollars retain both spouses' exact shares of an odd-dollar joint use.
structure PastUse where
  ownSeparate : Nat
  spouseSeparate : Nat
  together : Nat
  deriving Repr,ToJson,FromJson

def ownUse2 (p : PastUse) := 2*p.ownSeparate+p.together
def spouseUse2 (p : PastUse) := 2*p.spouseSeparate+p.together
def nextJoint (p : PastUse) (u : Nat) := {p with together := p.together+u}
theorem spouses_half (p : PastUse) (u : Nat) :
    Quoted.interpret (.directive sharedExclusion) (some true) (conveyed (some true) none) = yesEntry .affirm true ∧
    ownUse2 (nextJoint p u) = ownUse2 p + u ∧
    spouseUse2 (nextJoint p u) = spouseUse2 p + u ∧
    ownUse2 p + spouseUse2 p = 2*(p.ownSeparate+p.spouseSeparate+p.together) := by
  refine ⟨sufficient_effect sharedExclusion .inCase _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp only [nextJoint,ownUse2,spouseUse2];omega

def limitDollars2 (separate : Bool) (prior2 : Nat) :=
  (if separate then 10000000 else 20000000)-prior2
def cap2025x2 (separate : Bool) (prior2 basis : Nat) :=
  max (limitDollars2 separate prior2) (20*basis)
theorem aggregate_limit (sep : Bool) (used2 b : Nat) :
    Lists.read (.quantity .greater) [20,21] (Lists.pair 20 21 (limitDollars2 sep used2) (20*b:Nat)) =
        .resolved (.amount ⟨cap2025x2 sep used2 b,1⟩) ∧
    cap2025x2 sep (2*used2) b = 2*oldLimit sep used2 b := by
  refine ⟨Lists.larger_pair ..,?_⟩
  cases sep <;> simp only [cap2025x2,limitDollars2,oldLimit,Bool.false_eq_true,ite_false,ite_true] <;> omega

structure IssueValue where
  atIssue : Nat
  decreasesInIssueBasis : Nat
  subsequentAdditions : Nat
def allowedBasis (b : IssueValue) := b.atIssue-b.decreasesInIssueBasis
def capitalFloor (basis fmv : Nat) := max basis fmv
theorem original_amount (b : IssueValue) (adjusted fmv : Nat) :
    Quoted.interpret (.directive basisLimit) (some true) (conveyed (some true) none) = yesEntry .affirm true ∧
    allowedBasis {b with subsequentAdditions := capitalFloor adjusted fmv} = allowedBasis b ∧
    fmv ≤ capitalFloor adjusted fmv ∧ adjusted ≤ capitalFloor adjusted fmv := by
  refine ⟨sufficient_effect basisLimit .purposes _ _ (by check_words) rfl (by decide) rfl rfl rfl,rfl,?_⟩
  unfold capitalFloor; omega

-- For later taxable years. The rate date follows the §1223
-- holding period. Do not change the gross-asset issuance date.
theorem effective_holding (first sale : Nat) (inOrdinaryWindow : 20090217 < first ∧ first ≤ 20250704)
    (held : first + 50000 < sale) (zone : Bool) :
    Quoted.interpret (.directive olderRate) (some true) (conveyed (some true) none) = yesEntry .affirm true ∧
    Assets.exclusionRate first sale zone = (if first ≤ 20100927 then 75 else 100) := by
  refine ⟨sufficient_effect olderRate .inCase _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [Assets.exclusionRate,tier,show ¬first > 20250704 by omega,show ¬first ≤ 19930810 by omega,
        show ¬sale ≤ first+50000 by omega,show ¬first ≤ 20090217 by omega]
  by_cases early : first ≤ 20100927 <;> simp [early]

theorem later_residual (x : Assets.IssuerLimits) (later : x.start > 20250704) :
    let used := x.previousEitherVintage+x.takenOnOldThisYear
    Lists.read (.quantity .sum) [32,33] (Lists.pair 32 33 x.previousEitherVintage x.takenOnOldThisYear) =
      .resolved (.amount ⟨used,1⟩) ∧
    (x.earlierNewEligibleExceededApplicableDollarLimit → Assets.applicableDollar x true = 0) ∧
    (Assets.applicableDollar x true > 0 →
      Assets.applicableDollar x true + used =
        Assets.indexedLimit x.start 15000000 x.indexedIncreaseOn15M / (if x.separate then 2 else 1)) := by
  refine ⟨Lists.add_pair ..,?_⟩
  simp [Assets.applicableDollar,show ¬x.start ≤ 20250704 by omega]; grind
end TaxLaw.Norms
