import TaxLaw.ExpandedLifeReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers (ReservePoint taxReserve)

inductive ReserveMethod where
  | crvm | carvm | noncancelableHealth | otherNAIC | closestAbsentNAIC
  deriving Repr, FromJson, ToJson, DecidableEq
inductive SupplementalBenefit where
  | guaranteedInsurability | accidentalDeathOrDisability | conversion | disabilityWaiver
  | otherPrescribed | oldTermOrAnnuity | none
  deriving Repr, FromJson, ToJson, DecidableEq

structure ReserveValuation where
  method : ReserveMethod
  methodPrice : Nat
  netPremiumDeficiency : Nat := 0
  surrenderOrPensionFund : Nat
  surrenderPenalty : Nat := 0
  marketAdjustment : Int := 0
  modifiedGuaranteed : Bool := false
  pension : Bool := false
  pensionAdjustmentByRegulation : Bool := false
  segregated817 : Option Nat := none
  statement : Nat
  excludedDeferredUncollected : Nat := 0
  premiumRequired : Bool := true
  foreignBranchOfDomesticLife : Bool := false
  localResidentCovered : Bool := false
  branchRequiredAtStart : Bool := false
  noncontiguous : Bool := false
  requiredForeignMinimum : Nat := 0
  foreignNetLevel : Nat := 0
  supplement : SupplementalBenefit := .none
  hasSeparateCharge : Bool := false
  noOtherSurrenderValueAvailable : Bool := false
  issueYear : Nat := 2025
  filedBefore1984AndOnFileLocally : Bool := false
  oldBenefitMeetsReferencedTests : Bool := false
  supplementalComputedSeparately : Bool := false
  actuarialMethodsAndFactsEstablished : Bool
  deriving Repr, FromJson, ToJson

def foreignReserveFloor (x : ReserveValuation) :=
  if x.foreignBranchOfDomesticLife && x.localResidentCovered && x.branchRequiredAtStart && x.noncontiguous
  then min x.requiredForeignMinimum x.foreignNetLevel else 0
def separateBenefit (x : ReserveValuation) :=
  match x.supplement with
  | .none => false
  | .oldTermOrAnnuity => x.issueYear < 1989 && x.filedBefore1984AndOnFileLocally && x.oldBenefitMeetsReferencedTests
  | _ => x.hasSeparateCharge && x.noOtherSurrenderValueAvailable
def surrender807 (x : ReserveValuation) :=
  let applies := x.modifiedGuaranteed && (!x.pension || x.pensionAdjustmentByRegulation)
  let adjustment := if applies then x.marketAdjustment else 0
  ((x.surrenderOrPensionFund : Int) + adjustment - x.surrenderPenalty).toNat
def reservePoint807 (x : ReserveValuation) : ReservePoint :=
  ⟨surrender807 x,x.methodPrice-x.netPremiumDeficiency,x.statement-x.excludedDeferredUncollected,
    x.segregated817,x.premiumRequired⟩

-- Resolve any conflict between a foreign floor and a statement cap
-- outside this computation. The reserve method and separate benefits
-- are supplied on the applicable valuation date, not the issue date.
def reserveSupported (x : ReserveValuation) :=
  x.actuarialMethodsAndFactsEstablished && x.issueYear ≤ 2025 && x.netPremiumDeficiency ≤ x.methodPrice &&
    x.excludedDeferredUncollected ≤ x.statement && (!x.modifiedGuaranteed || x.segregated817.isNone) &&
    (!separateBenefit x || x.supplementalComputedSeparately) &&
    foreignReserveFloor x ≤ (reservePoint807 x).statutoryLimit
def valuedReserve (x : ReserveValuation) :=
  if !x.premiumRequired then 0 else max (taxReserve (reservePoint807 x)) (100*foreignReserveFloor x)
theorem foreign_floor_and_statement_cap (x : ReserveValuation) (h : reserveSupported x)
    (included : x.premiumRequired) :
    100*foreignReserveFloor x ≤ valuedReserve x ∧
    valuedReserve x ≤ 100*(reservePoint807 x).statutoryLimit := by
  have a := (Insurers.cannot_overreserve (reservePoint807 x)).1
  simp only [reserveSupported,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [valuedReserve,included,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  omega

-- Values in cents, including the discounted unpaid loss under §846.
-- Contract-by-contract §807(c)(3) floor precedes summing the book.
structure OtherObligations where
  unearned : Nat := 0
  unpaidLife : Nat := 0
  unpaidNonlifeDiscounted : Nat := 0
  noncontingentPVAndSurrender : List (Nat × Nat) := []
  dividendAccumulations : Nat := 0
  advance : Nat := 0
  premiumDeposits : Nat := 0
  reasonableGroupContingencies : Nat := 0
  unearnedAndAdvanceOutside816b1B : Nat := 0
  deriving Repr, FromJson, ToJson
def obligationPV (x : OtherObligations) :=
  (x.noncontingentPVAndSurrender.map (fun a => max a.1 a.2)).sum
def eightyPercentPremium (x : OtherObligations) := (4*x.unearnedAndAdvanceOutside816b1B+2)/5
def otherReserves807 (x : OtherObligations) :=
  x.unearned+x.unpaidLife+x.unpaidNonlifeDiscounted+obligationPV x+x.dividendAccumulations+
    x.advance+x.premiumDeposits+x.reasonableGroupContingencies -
    x.unearnedAndAdvanceOutside816b1B+eightyPercentPremium x
structure ReserveSheet where
  -- Use the old method at year-end for affected pre-year contracts.
  openContract : ReserveValuation
  closeContract : ReserveValuation
  opening : OtherObligations
  closing : OtherObligations
  taxExemptInterest : Nat
  growth264f : PolicyValue
  movementReflected817 : Int
  newBasisForPriorContracts : Option (Nat × Nat) := none
  consentAndMethodChange : Bool := false
  remaining481WhenCeasesNextYear : Option Int := none
  carryover381c22 : Bool := false
  valuationsDistinctItemsAndDatesVerified : Bool
  deriving Repr, FromJson, ToJson
def bookReserve (p : ReserveValuation) (x : OtherObligations) :=
  valuedReserve p + otherReserves807 x
def annualChange807 (x : ReserveSheet) :=
  Insurers.movement (bookReserve x.openContract x.opening) (bookReserve x.closeContract x.closing)
    (x.taxExemptInterest+policyGrowth x.growth264f) x.movementReflected817
def sheetSupported (x : ReserveSheet) :=
  x.valuationsDistinctItemsAndDatesVerified && reserveSupported x.openContract && reserveSupported x.closeContract &&
    x.opening.unearnedAndAdvanceOutside816b1B ≤ x.opening.unearned+x.opening.advance &&
    x.closing.unearnedAndAdvanceOutside816b1B ≤ x.closing.unearned+x.closing.advance &&
    (x.movementReflected817 == 0 || x.closeContract.segregated817.isSome) &&
    x.newBasisForPriorContracts.all (fun (_,old) =>
      x.consentAndMethodChange && old ≤ bookReserve x.closeContract x.closing)
end TaxLaw.CorporateEarningsLaw
