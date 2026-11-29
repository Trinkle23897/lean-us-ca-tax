import TaxLaw.ReadingGroup
import TaxLaw.PteConsent
import TaxLaw.PartnerProfit
import TaxLaw.RevisedStateCredit
namespace TaxLaw.MembersLaw
open Lean
open PteLedger PassThrough
open California (Date)

deriving instance DecidableEq for PteLedger.Administration, PteLedger.Summary

def electPeriod (newer : Bool) (q : Annual) :=
  if q.laterPart == newer then (annual q).toOption else none

def ElectedPeriod (newer : Bool) (q : Annual) (v : Summary) :=
  q.laterPart = newer ∧ confirmed q ∧ operative q ∧
  (∀ c ∈ v.result.byOwner, c.computedReduction ≤ c.grossCredit) ∧
  v = annually q ∧
  (v.procedure.bindEachMemberIrrevocablyForYear ↔
    entityEligible q.facts ∧ q.facts.timelyOriginalElection ∧
      (newer ∨ ¬firstDue q.period ∨ 100*q.facts.firstPaidByApplicableJuneDeadline ≥ required q.facts.previousTax)) ∧
  v.procedure.amountWithOtherTaxOrFee = q.otherTaxAndFees +
      (if v.result.bindingElection then StateOwner.amount (StateOwner.netAmount q.facts) else 0) ∧
  v.result.originalDueBalance + q.facts.firstPaidByApplicableJuneDeadline =
    v.result.additionalTax + v.result.excessOrUnapplied

theorem when_ok {V : Type} (x : Except String V) (v : V) :
    x.toOption = some v ↔ x = .ok v := by cases x <;> simp [Except.toOption]

theorem by_period (n : Bool) (q : Annual) (v : Summary) :
    electPeriod n q = some v ↔ ElectedPeriod n q v := by
  have reduced (w : Summary) :
      (w.result.byOwner.any fun c => c.computedReduction > c.grossCredit) = false ↔
      (∀ c ∈ w.result.byOwner, c.computedReduction ≤ c.grossCredit) := by simp
  unfold electPeriod ElectedPeriod
  by_cases g : q.laterPart = n
  · subst n
    simp only [beq_self_eq_true,↓reduceIte,when_ok,true_and]
    constructor
    · intro a
      obtain ⟨h,p,u⟩ := covered_filing _ _ a
      refine ⟨h,p,?_,u,original_required _ _ a,not_instead _ _ a⟩
      apply (reduced _).mp
      simp only [annual,h,p,Bool.not_true,Bool.false_eq_true,↓reduceIte,←u] at a
      split at a
      · contradiction
      · rename_i r; simpa using r
    · rintro ⟨h,p,c,rfl,_⟩
      simp only [annual,h,p,(reduced _).mpr c,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  · simp [g]

def classOfEntity (e : EntityElection) := StateOwner.qualifyingEntity e
theorem by_owners (e : EntityElection) (b : Bool) :
    some (classOfEntity e) = some b ↔
    (b = true ↔ legalForm e ∧ investorTypes e ∧
       ¬e.publiclyTraded ∧ ¬e.permittedOrRequiredCombinedGroup) := by
  simp only [classOfEntity,StateOwner.qualifyingEntity,entityEligible,legalForm,investorTypes]
  grind

def includedOwner (q : Claimant) : Option (Bool × Nat × Nat) :=
  let n := amountIncluded q.membership q.shareTaxable q.guaranteed
  if q.sameTaxYearAllocationsAndOtherFactsConfirmed then
    some (qualifies q.membership,n,StateOwner.amount n) else none

theorem owner_share (q : Claimant) (v : Bool × Nat × Nat) :
    includedOwner q = some v ↔
    q.sameTaxYearAllocationsAndOtherFactsConfirmed ∧
    (v.1 = true ↔ named q.membership ∧ q.membership.memberOfElectingEntity ∧
      q.membership.form ≠ .otherDisregarded) ∧
    v.2.1 = (if v.1 then (q.shareTaxable+q.guaranteed).toNat else 0) ∧
    v.2.2 = (93*v.2.1+500)/1000 := by
  have t : qualifies q.membership ↔ named q.membership ∧ q.membership.memberOfElectingEntity ∧
      q.membership.form ≠ .otherDisregarded := by
    simp only [qualifies,exemption,entrant]; cases q.membership.form <;> simp
  rw [←t]
  rcases v with ⟨e,n,k⟩
  simp only [includedOwner,amountIncluded,StateOwner.amount]
  grind

def yearWith (n : Bool) (year : Nat) := PteLedger.periodCase year 1 1 false (if n then 999 else 1000)
def reductionExample : Annual :=
  {yearWith true 2026 with facts := StateOwner.exampleFTB 10000}
end TaxLaw.MembersLaw
