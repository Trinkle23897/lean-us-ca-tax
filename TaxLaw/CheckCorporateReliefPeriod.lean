import TaxLaw.CheckCorporateRevivorApplication

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

structure RevivorForPeriod where
  suspensionStarted : Date
  certificateIssued : Date
  hypotheticalCorporationTaxOrLLCTaxAndFee : Nat
  minimumForPeriod : Nat
  tax23731IfExemptOrganizationOrTrust : Option Nat
  deriving Repr, ToJson, FromJson

structure ContractPeriod where
  requestedBeginning : Date
  endsOnGrantDate : Date
  isStartOfTaxableYear : Bool
  taxForPeriod : Nat
  earlierApplicationAndRevivorForPeriod : Option RevivorForPeriod
  deriving Repr, ToJson, FromJson

def reliablePeriod (p : ContractPeriod) :=
  p.requestedBeginning.valid && p.endsOnGrantDate.valid &&
  p.earlierApplicationAndRevivorForPeriod.all (fun r =>
    r.suspensionStarted.valid && r.certificateIssued.valid &&
    r.suspensionStarted.stamp ≤ r.certificateIssued.stamp && r.certificateIssued.stamp ≤ p.endsOnGrantDate.stamp &&
    (r.tax23731IfExemptOrganizationOrTrust.isSome || r.minimumForPeriod ≤ r.hypotheticalCorporationTaxOrLLCTaxAndFee))

def firstDateForCure (p : ContractPeriod) :=
  p.requestedBeginning.stamp ≤ p.endsOnGrantDate.stamp &&
    match p.earlierApplicationAndRevivorForPeriod with
    | none => p.isStartOfTaxableYear
    | some r => r.suspensionStarted == p.requestedBeginning && r.certificateIssued.stamp > 19900101

def AllowableInterval (p : ContractPeriod) :=
  ((p.isStartOfTaxableYear ∧ p.earlierApplicationAndRevivorForPeriod = none) ∨
    ∃ r, p.earlierApplicationAndRevivorForPeriod = some r ∧ p.requestedBeginning = r.suspensionStarted ∧
      (19910101 ≤ r.certificateIssued.stamp ∨
       (19900101 < r.certificateIssued.stamp ∧ r.certificateIssued.stamp < 19910101))) ∧
    p.requestedBeginning.stamp ≤ p.endsOnGrantDate.stamp

theorem revival_changes_start (p : ContractPeriod) :
    firstDateForCure p ↔ AllowableInterval p := by
  cases h : p.earlierApplicationAndRevivorForPeriod <;>
    simp [firstDateForCure,AllowableInterval,h] <;> grind

def inclusiveCharge (p : ContractPeriod) :=
  (civilDay p.endsOnGrantDate + 1 - civilDay p.requestedBeginning) * 10000

def dailyChargeForCure (p : ContractPeriod) :=
  let gross := inclusiveCharge p
  match p.earlierApplicationAndRevivorForPeriod with
  | none => min gross p.taxForPeriod
  | some r =>
    match r.tax23731IfExemptOrganizationOrTrust with
    | some tax => min gross tax
    | none => max r.minimumForPeriod (min gross r.hypotheticalCorporationTaxOrLLCTaxAndFee)

def LesserOf (n a b : Nat) := n ≤ a ∧ n ≤ b ∧ (a = n ∨ b = n)
def DailyPenalty (p : ContractPeriod) (c : Nat) :=
  let gross := 100 * 100 * (civilDay p.endsOnGrantDate + 1 - civilDay p.requestedBeginning)
  (p.earlierApplicationAndRevivorForPeriod = none ∧ LesserOf c p.taxForPeriod gross) ∨
  ∃ r, p.earlierApplicationAndRevivorForPeriod = some r ∧
    ((∃ tax, r.tax23731IfExemptOrganizationOrTrust = some tax ∧ LesserOf c tax gross) ∨
      (r.tax23731IfExemptOrganizationOrTrust = none ∧
       ((min gross r.hypotheticalCorporationTaxOrLLCTaxAndFee < r.minimumForPeriod ∧ c = r.minimumForPeriod) ∨
         (r.minimumForPeriod ≤ c ∧ LesserOf c r.hypotheticalCorporationTaxOrLLCTaxAndFee gross))))

theorem band_after_revivor (p : ContractPeriod) (c : Nat) :
    dailyChargeForCure p = c ↔ DailyPenalty p c := by
  cases h : p.earlierApplicationAndRevivorForPeriod with
  | none => simp [dailyChargeForCure,DailyPenalty,LesserOf,h,inclusiveCharge]; omega
  | some r =>
    cases u : r.tax23731IfExemptOrganizationOrTrust <;>
      simp [dailyChargeForCure,DailyPenalty,LesserOf,h,u,inclusiveCharge] <;> omega

def fiveDayPetition : ContractPeriod :=
  ⟨⟨2025,2,27⟩,⟨2025,3,3⟩,false,110000,some ⟨⟨2025,2,27⟩,⟨2025,3,1⟩,95000,80000,none⟩⟩

theorem ubit_overrides_minimum :
    dailyChargeForCure fiveDayPetition = 80000 ∧
    dailyChargeForCure { fiveDayPetition with
      earlierApplicationAndRevivorForPeriod := fiveDayPetition.earlierApplicationAndRevivorForPeriod.map
        fun r => {r with tax23731IfExemptOrganizationOrTrust := some 1800} } = 1800 := by decide +kernel
end TaxLaw.CheckCorporate
