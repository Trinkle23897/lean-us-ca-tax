import TaxLaw.CheckCaliforniaAgency
import California.Year

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive SecuredYear where
  | ending2025 | starting2025
  deriving Repr, DecidableEq, ToJson, FromJson

def SecuredYear.start : SecuredYear → Nat
  | .ending2025 => 2024
  | .starting2025 => 2025

/-- The most recent affirmative resolution, with any termination by
    subsequent resolution. No resolution is represented by none. -/
structure SupervisorsResolution where
  county : Nat
  effectiveAssessmentYear : Nat
  adoptedInstant : Int
  requiredInstallmentEntryInstantForEffectiveYear : Int
  firstYearDiscontinued : Option Nat
  deriving Repr, ToJson, FromJson

structure Roll where
  fiscalYear : SecuredYear
  county : Nat
  resolution : Option SupervisorsResolution
  deriving Repr, ToJson, FromJson

def alternative (x : Roll) : Bool :=
  x.resolution.any fun r => r.county == x.county && r.effectiveAssessmentYear ≤ x.fiscalYear.start &&
    r.adoptedInstant < r.requiredInstallmentEntryInstantForEffectiveYear &&
    !r.firstYearDiscontinued.any (· ≤ x.fiscalYear.start)

def supervisorsOrdered (x : Roll) : Prop :=
  ∃ r, x.resolution = some r ∧ x.county = r.county ∧
    r.requiredInstallmentEntryInstantForEffectiveYear > r.adoptedInstant ∧
    x.fiscalYear.start ≥ r.effectiveAssessmentYear ∧
    (∀ y, r.firstYearDiscontinued = some y → x.fiscalYear.start < y)

theorem alternative_agrees (x : Roll) : alternative x = true ↔ supervisorsOrdered x := by
  cases h : x.resolution with
  | none => simp [alternative,supervisorsOrdered,h]
  | some r =>
    cases t : r.firstYearDiscontinued <;> simp [alternative,supervisorsOrdered,h,t] <;> grind

def displacedSections : List Nat := [2605,2606,2607,2617,2618,2621,2624]

inductive SecuredChapter where
  | ordinary
  | alternativeInThisCounty (supersedes : List Nat)
  deriving Repr, DecidableEq, ToJson

def chapterRun (x : Roll) : Outcome SecuredChapter :=
  resolveCases true (alternative x) .ordinary (.alternativeInThisCounty displacedSections)

def chapterLaw (x : Roll) : Outcome SecuredChapter → Prop :=
  legalCases True (supervisorsOrdered x) .ordinary (.alternativeInThisCounty displacedSections)

theorem chapter_agrees (x : Roll) (y : Outcome SecuredChapter) :
    chapterRun x = y ↔ chapterLaw x y := by apply cases_agree <;> simp [alternative_agrees]

def sampleCounty (splitPersonal : Bool) : Roll :=
  ⟨.starting2025,1,if splitPersonal then some ⟨1,2024,15,16,none⟩ else none⟩

def securedChapter : Rule := rule chapterLaw chapterRun chapter_agrees (sampleCounty true)

inductive PropertyClass where
  | realEstate | possessoryInterest | personalCrossSecured | otherPersonal | otherLevy
  deriving Repr, DecidableEq, ToJson, FromJson

def realty (k : PropertyClass) := k == .realEstate || k == .possessoryInterest

structure PropertyCharge where
  roll : Roll
  kind : PropertyClass
  securedRoll : Bool
  lienOnLand : Bool
  collectedWithCountyTaxOrSecuredRollTaxOrAssessment : Bool
  annualCents : Nat
  rollPutsOddCentInSecondInstallment : Bool
  deriving Repr, ToJson, FromJson

inductive BillingRule where
  | november | february | landLien
  deriving Repr, DecidableEq

def taxedOnRoll (alt : Bool) (ruleFor : BillingRule) (b : PropertyCharge) : Bool :=
  alternative b.roll == alt &&
    (if ruleFor == .landLien then alt && b.lienOnLand && b.collectedWithCountyTaxOrSecuredRollTaxOrAssessment
     else b.securedRoll && b.kind != .otherLevy && (alt || ruleFor != .february || realty b.kind))

def billingApplies (alt : Bool) (purpose : BillingRule) (b : PropertyCharge) : Prop :=
  (alt ↔ supervisorsOrdered b.roll) ∧
    ((purpose = .landLien ∧ alt ∧ b.collectedWithCountyTaxOrSecuredRollTaxOrAssessment ∧ b.lienOnLand) ∨
      (purpose ≠ .landLien ∧ b.kind ≠ .otherLevy ∧ b.securedRoll ∧
       (purpose = .february → alt ∨ b.kind = .realEstate ∨ b.kind = .possessoryInterest)))

theorem taxed_agrees (alt : Bool) (k : BillingRule) (b : PropertyCharge) :
    taxedOnRoll alt k b = true ↔ billingApplies alt k b := by
  simp [taxedOnRoll,billingApplies,realty,← alternative_agrees]; grind

def firstAmount (alt : Bool) (b : PropertyCharge) : Nat :=
  if alt || realty b.kind then
    if b.rollPutsOddCentInSecondInstallment then b.annualCents/2 else (b.annualCents+1)/2
  else b.annualCents

/-- Equal halves up to one cent. The roll fixes which side may be larger. -/
def splitAmountLaw (alt : Bool) (b : PropertyCharge) (first second : Nat) : Prop :=
  first + second = b.annualCents ∧
  if alt ∨ b.kind = .possessoryInterest ∨ b.kind = .realEstate then
    if b.rollPutsOddCentInSecondInstallment then first ≤ second ∧ second ≤ first+1
      else second ≤ first ∧ first ≤ second+1
  else second = 0

theorem halves_agree (alt : Bool) (b : PropertyCharge) (a c : Nat) :
    (firstAmount alt b = a ∧ b.annualCents - firstAmount alt b = c) ↔ splitAmountLaw alt b a c := by
  simp [firstAmount,realty,splitAmountLaw]; grind

structure InstallmentSchedule where
  dueNovemberFirst : California.Date
  firstCents : Nat
  dueFebruaryFirst : Option California.Date
  secondCents : Nat
  deriving Repr, DecidableEq, ToJson

def installmentRun (alt : Bool) (k : BillingRule) (b : PropertyCharge) : Outcome InstallmentSchedule :=
  let n := firstAmount alt b
  ordinaryWhen (taxedOnRoll alt k b)
    ⟨⟨b.roll.fiscalYear.start,11,1⟩, n,
      if alt || realty b.kind then some ⟨b.roll.fiscalYear.start+1,2,1⟩ else none, b.annualCents-n⟩

def installmentLaw (alt : Bool) (k : BillingRule) (b : PropertyCharge) : Outcome InstallmentSchedule → Prop :=
  effectLaw (billingApplies alt k b) fun r =>
    splitAmountLaw alt b r.firstCents r.secondCents ∧
    r.dueNovemberFirst = ⟨b.roll.fiscalYear.start,11,1⟩ ∧
    (r.dueFebruaryFirst =
        if b.kind = .possessoryInterest ∨ b.kind = .realEstate ∨ alt then
          some ⟨b.roll.fiscalYear.start+1,2,1⟩ else none)

theorem installment_agrees (alt : Bool) (k : BillingRule) (b : PropertyCharge) (y : Outcome InstallmentSchedule) :
    installmentRun alt k b = y ↔ installmentLaw alt k b y := by
  apply effect_agrees (taxed_agrees alt k b)
  rintro ⟨d,a,e,c⟩
  simp [← halves_agree,realty]; grind

def parcelBill (alt : Bool) : PropertyCharge := ⟨sampleCounty alt,.realEstate,true,true,true,10001,false⟩

def installment (alt : Bool) (k : BillingRule) : Rule :=
  rule (installmentLaw alt k) (installmentRun alt k) (installment_agrees alt k) (parcelBill alt)

theorem strict_resolution_deadline_and_odd_cent :
    alternative ⟨.starting2025,1,some ⟨1,2025,15,15,none⟩⟩ = false ∧
    alternative ⟨.starting2025,1,some ⟨1,2024,13,15,some 2025⟩⟩ = false ∧
    installmentRun false .november {parcelBill false with kind := .otherPersonal} =
      .ordinary ⟨⟨2025,11,1⟩,10001,none,0⟩ ∧
    installmentRun true .november {parcelBill true with kind := .otherPersonal} =
      .ordinary ⟨⟨2025,11,1⟩,5001,some ⟨2026,2,1⟩,5000⟩ ∧
    firstAmount true {parcelBill true with rollPutsOddCentInSecondInstallment := true} = 5000 := by decide +kernel

end TaxLaw.CheckCalifornia
