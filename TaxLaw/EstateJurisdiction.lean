import TaxLaw.ExciseRecovery
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
structure Installment where
  due : Date
  amountCents : Nat
  paidAsOfSuitCents : Nat
  deriving Repr,ToJson,FromJson
structure EstateCase where
  tribunal : Tribunal
  broughtByEstateRepresentativeToDetermineEstateTaxOrRefund : Bool
  incompletePaymentDueTo6166Election : Bool
  brought : Date
  installments : List Installment
  acceleratedAnyPortion : Bool
  pending2001TaxCourtCase : Bool
  deficiency6212Issued : Bool
  taxCourtPetitionTimeExpired : Bool
  pending7479 : Bool
  courtRedeterminedUnder7422j1 : Bool
  decisionFinal : Bool
  disallowedLiabilityCents : Nat
  amountsPaidCents : Nat
  courtCurrentlyDueInstallmentsCents : Nat
  deriving Repr,ToJson,FromJson
def unpaidDue (onDay : Date) (q : Installment) :=
  q.due.stamp ≤ onDay.stamp && q.paidAsOfSuitCents < q.amountCents
def protectedEstate (e : EstateCase) :=
  e.tribunal != .other && e.broughtByEstateRepresentativeToDetermineEstateTaxOrRefund &&
  e.incompletePaymentDueTo6166Election && !e.acceleratedAnyPortion &&
  !e.installments.any (unpaidDue e.brought) && !e.pending2001TaxCourtCase &&
  (!e.deficiency6212Issued || e.taxCourtPetitionTimeExpired) && !e.pending7479
def EstateConditions (e : EstateCase) :=
  e.tribunal ≠ .other ∧ e.broughtByEstateRepresentativeToDetermineEstateTaxOrRefund ∧
  e.incompletePaymentDueTo6166Election ∧ ¬e.acceleratedAnyPortion ∧
  (∀ p ∈ e.installments, p.due.stamp ≤ e.brought.stamp → p.amountCents ≤ p.paidAsOfSuitCents) ∧
  ¬e.pending2001TaxCourtCase ∧ (e.deficiency6212Issued → e.taxCourtPetitionTimeExpired) ∧ ¬e.pending7479
theorem estate_part_paid (e : EstateCase) : protectedEstate e ↔ EstateConditions e := by
  simp [protectedEstate,EstateConditions,unpaidDue,and_assoc];grind
structure EstateOrder where
  mayNotDeclineSolelyBecauseNotFullyPaid : Bool
  barredCollectionCents : Nat
  excessToRefundCents : Nat
  deriving Repr,DecidableEq,ToJson
def estateDates (e : EstateCase) :=
  e.brought.valid && e.installments.all (fun q => q.due.valid) &&
  (!e.incompletePaymentDueTo6166Election || !e.installments.isEmpty)
def estateOrder (e : EstateCase) : Option EstateOrder :=
  if estateDates e then some ⟨protectedEstate e,
    if e.courtRedeterminedUnder7422j1 && e.decisionFinal then e.disallowedLiabilityCents else 0,
    if e.courtRedeterminedUnder7422j1 then e.amountsPaidCents-e.courtCurrentlyDueInstallmentsCents else 0⟩ else none
def EstateTerms (e : EstateCase) (y : EstateOrder) :=
  estateDates e ∧ (y.mayNotDeclineSolelyBecauseNotFullyPaid ↔ EstateConditions e) ∧
  (y.barredCollectionCents = if e.courtRedeterminedUnder7422j1 ∧ e.decisionFinal then e.disallowedLiabilityCents else 0) ∧
  (y.excessToRefundCents = if e.courtRedeterminedUnder7422j1 then e.amountsPaidCents-e.courtCurrentlyDueInstallmentsCents else 0)
theorem estate_remedy (e : EstateCase) (r : EstateOrder) :
    estateOrder e = some r ↔ EstateTerms e r := by
  unfold EstateTerms;rw [←estate_part_paid]
  cases r;simp only [estateOrder,Bool.and_eq_true];split <;> grind
end TaxLaw.LiteralLaw
