import TaxLaw.UseDuringCare
import TaxLaw.BaseYear
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open California.Property (Base)
open CountyCharge (Plan)
def indexedCents (x : Base) := California.Property.factoredCents x
theorem current_inflation (x : Base) (n : Nat) :
    some (indexedCents x) = some n ↔
      match x with
      | .newlyEstablished appraised => n = 100*appraised
      | .continuing previous addition =>
        ∃ carry, BaseYear.inflate (100*previous) ⟨20250701,.october,335150,343575⟩ = some carry ∧
                      n = carry+100*addition := by
  cases x <;> simp [indexedCents,California.Property.factoredCents,BaseYear.inflate,BaseYear.multiplier,
     BaseYear.series,eq_comm]; omega
structure Unit where
  assessment : Base
  fullCashDollars : Nat
  deriving Repr,ToJson,FromJson
def appraise (x : Unit) := California.Property.assessedCents x.assessment x.fullCashDollars
theorem lesser_of (x : Unit) (v : Nat) :
    some (appraise x) = some v ↔
      let cash := 100*x.fullCashDollars
      let fixed := indexedCents x.assessment
      ((cash ≤ fixed ∧ v = cash) ∨ (fixed < cash ∧ v = fixed)) := by
  simp only [appraise,indexedCents,California.Property.assessedCents,Option.some.injEq];omega
-- Express the full value after special valuation rules have applied.
def ratio (fiscalBegins : Nat) := if fiscalBegins ≤ 1980 then 25 else 100
def currentRatio (subjectToGeneralPropertyTax : Bool) := if subjectToGeneralPropertyTax then some (ratio 2025) else none
theorem whole_value (b : Bool) (n : Nat) :
    currentRatio b = some n ↔ b ∧ n = 100 := by simp [currentRatio,ratio,eq_comm]
theorem ratio_comparison (y n : Nat) :
    some (ratio y) = some n ↔ (y < 1981 ∧ n = 25) ∨ (1981 ≤ y ∧ n = 100) := by
  unfold ratio; split <;> simp <;> omega
def ordinaryAttachment (yearOfStart : Nat) := (California.Date.mk yearOfStart 1 1,1)
theorem minute_after_midnight (y : Nat) (v : Date × Nat) :
    some (ordinaryAttachment y) = some v ↔
      v.1.year = y ∧ v.1.month = 1 ∧ v.1.day = 1 ∧ v.2 = 1 := by
  obtain ⟨⟨_,_,_⟩,_⟩ := v
  simp [ordinaryAttachment,eq_comm,and_assoc]

def datesInOrder : Realty.FilingTime → Bool
  | .filed d _ first last => [d,first,last].all Date.valid &&
      20250215 ≤ first.stamp && 20251210 ≤ last.stamp && first.stamp ≤ last.stamp
  | _ => true
def eligibleAmount (x : TaxableHome) := if datesInOrder x.effectiveClaim then some (homeowners x) else none
theorem validated_exemption (x : TaxableHome) (v : Nat) :
    eligibleAmount x = some v ↔ datesInOrder x.effectiveClaim ∧
      ((x.owner ∧ x.veteranClaimed = false ∧ deemed x.occupancy ∧ v = allowance x) ∨
       ((x.owner = false ∨ x.veteranClaimed ∨ ¬deemed x.occupancy) ∧ v = 0)) := by
  rw [←proof_of_residence]
  simp [eligibleAmount]

def dwellingOf (x : Realty.Lien) (o : Bool) (u : Realty.Occupation) (t : Realty.FilingTime) : TaxableHome :=
   ⟨o,false,u,t,appraise ⟨x.base,x.market⟩⟩
theorem ordinary_roll (x : Realty.Lien) (o : Bool) (u : Realty.Occupation) (t : Realty.FilingTime)
    (sel : x.exemption = .ordinary o u t) (v : California.Property.Bill)
    (ok : Realty.annual x = .ok v) :
    eligibleAmount (dwellingOf x o u t) = some v.exemptCents ∧
    indexedCents x.base = v.factoredCents ∧ appraise ⟨x.base,x.market⟩ = v.assessedCents ∧
    v.exemptCents + v.taxableCents = v.assessedCents := by
  unfold Realty.annual at ok
  rw [sel] at ok
  have done (dates : datesInOrder t) (e : v = CountyCharge.secured
      ⟨x.base,x.market,Realty.homeowner o false u t,x.approvedDebtPPM,x.directChargesCents⟩) :
      eligibleAmount (dwellingOf x o u t) = some v.exemptCents ∧
      indexedCents x.base = v.factoredCents ∧ appraise ⟨x.base,x.market⟩ = v.assessedCents ∧
      v.exemptCents + v.taxableCents = v.assessedCents := by
       subst v
       simp only [eligibleAmount,dwellingOf,dates,↓reduceIte]
       exact ⟨rfl,rfl,rfl,(CountyCharge.roll_amount _).2⟩
  cases t with
  | carried | notFiled => exact done rfl (Except.ok.inj ok).symm
  | filed a five first last =>
    dsimp only at ok
    split at ok
    · simp [Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    · apply done (by simp_all [datesInOrder])
      exact (Except.ok.inj ok).symm
end TaxLaw.RealLaw
