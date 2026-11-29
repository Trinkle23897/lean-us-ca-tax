import TaxLaw.ChildTerritory
namespace TaxLaw.FilingCredit
open Lean
-- §32(n) describes substitutions for a taxable year BEGINNING
-- in 2021. Values below never enter a 2025 return. Other indexed
-- amounts, the rest of ARPA and 2021 forms remain outside this query.
structure Youth where
  student25Ab3Months : Nat
  fosterPlacementUnderEligibleTitleIVbOrEOnOrAfterFourteenthBirthday : Bool
  consentToFosterStatusDisclosure : Bool
  homelessCertificationInPrescribedManner : Bool
  unaccompanied : Bool
  homeless : Bool
  atRiskOfHomelessness : Bool
  selfSupporting : Bool
  deriving Repr, FromJson, ToJson

def youngerMinimum (p : Youth) :=
  (p.fosterPlacementUnderEligibleTitleIVbOrEOnOrAfterFourteenthBirthday && p.consentToFosterStatusDisclosure) ||
  (p.homelessCertificationInPrescribedManner && p.unaccompanied &&
     (p.homeless || (p.atRiskOfHomelessness && p.selfSupporting)))

def minimumIn2021 (p : Youth) :=
  if youngerMinimum p then 18 else if 5 ≤ p.student25Ab3Months then 24 else 19

structure Special32 where
  minimumAge : Nat
  hasUpperAgeLimit : Bool
  childlessCreditBp : Nat
  childlessPhaseBp : Nat
  childlessNominalEarned : Nat
  childlessNominalPhase : Nat
  indexTheseTwoNominalAmounts : Bool
  deriving Repr, ToJson, DecidableEq

def temporary32 (beginYear : Nat) (p : Youth) : Option Special32 :=
  if beginYear == 2021 then some ⟨minimumIn2021 p,false,1530,1530,9820,11610,false⟩ else none

theorem temporary_substitution (y : Nat) (p : Youth) :
    (temporary32 y p).isSome = true ↔ y = 2021 := by simp [temporary32]

theorem special_ages (p : Youth) :
    (minimumIn2021 p = 18 ↔
      (p.fosterPlacementUnderEligibleTitleIVbOrEOnOrAfterFourteenthBirthday ∧ p.consentToFosterStatusDisclosure) ∨
      (p.homelessCertificationInPrescribedManner ∧ p.unaccompanied ∧
       (p.homeless ∨ (p.atRiskOfHomelessness ∧ p.selfSupporting)))) ∧
    (minimumIn2021 p = 24 ↔ ¬youngerMinimum p ∧ p.student25Ab3Months ≥ 5) ∧
    (minimumIn2021 p = 19 ↔ ¬youngerMinimum p ∧ p.student25Ab3Months < 5) := by
  unfold minimumIn2021
  split <;> simp_all [youngerMinimum] <;> grind

theorem no_special_2025 (p : Youth) : temporary32 2025 p = none := rfl
end TaxLaw.FilingCredit
