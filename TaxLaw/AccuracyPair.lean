import TaxLaw.AccuracyBasis
namespace TaxLaw.Sanctions
open SourceReading Procedure Merchants Lean
structure Defense where
  items : List ProtectedItem
  penaltyAbatedOnNonprotectedForGoodFaithAndCause : Nat
  deriving Repr,FromJson,ToJson
structure Filed where
  reported : Personal.Input
  corrected : Personal.Input
  federal : Defense
  california : Defense
  onlySubstantialOrdinaryUnderstatementBasesVerifiedNoRebatesNoOtherAssessment : Bool
  deriving Repr,FromJson,ToJson
structure Portion where
  actualTax : Nat
  shownTax : Nat
  understatement : Nat
  countable : Nat
  thresholdCents : Nat
  appliesOnSize : Bool
  additionCents : Nat
  deriving Repr,ToJson,DecidableEq
def personalSize (us qbi : Bool) (due shown exclude forCause : Nat) : Portion :=
  let t := TaxFigures.mk due shown 0 0
  let missing := understated t
  let hit := substantial us .personal qbi t exclude 0
  let count := missing-exclude
  ⟨due,shown,missing,count,level us .personal qbi due,hit,if hit then 20*(count-forCause) else 0⟩
theorem equality_excluded (us q : Bool) (n m ex r : Nat)
    (eq : 100*(n-m-ex) = level us .personal q n) :
    (personalSize us q n m ex r).additionCents = 0 := by
  simp [personalSize,substantial,understated,eq]
def ordinaryPortion (us q : Bool) (due shown : Int) (p : Defense) : Except String Portion := do
  let ex := (p.items.map protectedTax).sum
  let relief := p.penaltyAbatedOnNonprotectedForGoodFaithAndCause
  if shown<0 || due<shown || (p.items.map ProtectedItem.amount).sum > (due-shown).toNat ||
      ex + relief > (due-shown).toNat then throw "Need nonoverlapping verified exclusions and penalty relief."
  return personalSize us q due.toNat shown.toNat ex relief
structure TwoPortions where
  federal : Portion
  california : Portion
  totalAdditionsCents : Nat
  deriving Repr,ToJson,DecidableEq
def plain (t : Personal.Output) :=
  let f := t.federal.line
  f.totalTax == f.incomeTaxAfterCredits && f.refundableCredits == 0 &&
    t.california.otherRefundable == 0 && t.california.refundable == ({} : California.Refundables)
def recompute (x : Filed) : Except String TwoPortions := do
  let r ← Personal.calculate x.reported
  let a ← Personal.calculate x.corrected
  if !x.onlySubstantialOrdinaryUnderstatementBasesVerifiedNoRebatesNoOtherAssessment ||
      !plain r || !plain a || x.reported.base.household.filing != x.corrected.base.household.filing then
    throw "Use verified comparable ordinary income tax bases, no reportable items, fraud, refundable, payroll or other taxes."
  let f ← ordinaryPortion true (r.federal.line.qbiDeduction > 0)
    a.federal.line.netTax r.federal.line.netTax x.federal
  let c ← ordinaryPortion false false a.california.netTax r.california.netTax x.california
  return ⟨f,c,f.additionCents+c.additionCents⟩
def errorWage (added : Nat) (cause : Bool) : Filed :=
  let r := Cases.baseline
  let hh := {r.base.household with wages := r.base.household.wages+added}
  ⟨r,{r with base := {r.base with household := hh}},⟨[],if cause then 1000 else 0⟩,⟨[],0⟩,true⟩
end TaxLaw.Sanctions
