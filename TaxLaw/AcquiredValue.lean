import TaxLaw.LinkedDwelling
namespace TaxLaw.RealLaw
open Lean
open Wealth (Parcel Basis)
-- Individual, acquired outright. The context excludes IRD, alternative
-- valuations, §1014(f) conflicts, basis adjustments and special transfers.
def deathForm (p : Parcel) := match p.transfer with | .inherit .. => true | _ => false
def details (p : Parcel) :=
  match p.transfer with
  | .gift net tax => net ≤ p.marketForIncomeTax && tax ≤ net
  | .inherit none => true
  | .inherit (some g) =>
      let anniv := ISO.afterMonths g.donated 12
      g.donated.valid && anniv.valid && g.donated.stamp ≤ p.title.date.stamp &&
        anniv.stamp != p.title.date.stamp
def accruedBasis (p : Parcel) :=
  match p.transfer with
  | .gift amount tax => Wealth.gifted p.oldIncomeBasis p.marketForIncomeTax amount tax
  | .inherit source => Wealth.inherited p.oldIncomeBasis p.marketForIncomeTax
                        (source.any (Wealth.exception1014 p.title.date))
def basisOf (inheritance : Bool) (p : Parcel) :=
  if p.title.date.valid2025 && deathForm p == inheritance && details p
  then some (accruedBasis p) else none
def benefited (p : Parcel) (g : Wealth.DonatedBack) : Prop :=
  g.toDonorOrDonorSpouse ∧ g.basisOnGift < g.valueOnGift ∧ g.donated.stamp ≤ p.title.date.stamp ∧
  p.title.date.stamp < (ISO.afterMonths g.donated 12).stamp
def proper (p : Parcel) (b : Basis) : Prop :=
  let v := p.marketForIncomeTax
  let old := p.oldIncomeBasis
  match p.transfer with
  | .inherit o =>
    let prior := ∃ g, o = some g ∧ benefited p g
    (prior → b = ⟨old,old⟩) ∧ (¬prior → b = ⟨v,v⟩)
  | .gift net tax =>
    let add := min (min tax (v-old)) (if net = 0 then 0 else (tax*(v-old)+net/2)/net)
    b = ⟨old+add,min old v+add⟩
theorem right_basis (p : Parcel) (b : Basis) : accruedBasis p = b ↔ proper p b := by
  unfold accruedBasis proper
  cases p.transfer with
  | gift n a =>
    dsimp only
    simp only [Wealth.gifted]
    have h (old v : Nat) :
        (if n = 0 then 0 else min (v-old) (min a ((a*(v-old)+n/2)/n))) =
        min (min a (v-old)) (if n = 0 then 0 else (a*(v-old)+n/2)/n) := by split <;> omega
    rw [h,eq_comm]
  | inherit o =>
    have test : o.any (Wealth.exception1014 p.title.date) = true ↔
      ∃ g, o = some g ∧ benefited p g := by
        cases o <;> simp [Wealth.exception1014,benefited,and_assoc]
    dsimp only
    simp only [← test,Wealth.inherited]
    cases o.any (Wealth.exception1014 p.title.date) <;> simp [eq_comm]
theorem two_methods (d : Bool) (p : Parcel) (b : Basis) :
    basisOf d p = some b ↔ p.title.date.valid2025 ∧ deathForm p = d ∧ details p ∧ proper p b := by
  simp [basisOf,right_basis,and_assoc]
-- Cross-check the two bases against the prior executable.
theorem compared (p : Parcel) (v : Wealth.BasisComparison) (ok : Wealth.parcel p = .ok v) :
    familyEvent p.title = some (snapshot v.propertyRoll) ∧
    basisOf (deathForm p) p = some v.incomeTax := by
  unfold Wealth.parcel at ok
  by_cases h : p.title.exception != .none
  · simp [h,Bind.bind,Except.bind,throw,throwThe] at ok
  · simp only [h,Bool.false_eq_true,↓reduceIte] at ok
    cases t : Realty.transferValue p.title with
    | error e => simp [t,Bind.bind,Except.bind] at ok
    | ok a =>
      have f : familyEvent p.title = some (snapshot a) := by unfold familyEvent; rw [t];rfl
      have y := ((claim_and_valuation _ _).mp f).1
      simp only [t,Bind.bind,Except.bind] at ok
      cases c : p.transfer with
      | gift n k =>
        simp only [c] at ok
        split at ok
        · simp [throw,throwThe] at ok
        · simp [Pure.pure,Except.pure] at ok
          cases ok
          refine ⟨f,?_⟩
          simp [basisOf,accruedBasis,details,c,y]; grind
      | inherit w =>
        cases w with
        | none =>
          simp [c,Pure.pure,Except.pure] at ok
          cases ok
          exact ⟨f,by simp [basisOf,accruedBasis,details,c,y]⟩
        | some g =>
          simp only [c] at ok
          split at ok
          · simp [throw,throwThe] at ok
          · simp [Pure.pure,Except.pure] at ok
            cases ok
            refine ⟨f,?_⟩
            simp [basisOf,accruedBasis,details,c,y]; grind
theorem different_roll_same_basis (p : Parcel) (v : Realty.Transfer)
    (sameDay : v.date = p.title.date) (k : Bool) :
    basisOf k {p with title:=v} = basisOf k p := by
  unfold basisOf accruedBasis deathForm details
  dsimp only
  rw [sameDay]
end TaxLaw.RealLaw
