import TaxLaw.CheckCaliforniaService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

structure TaxBill where
  yearIntroduced : Nat
  createsNewBenefitUnderPart10Or11 : Bool
  createsExemptionFromPart1Taxes : Bool
  grossIncomeExclusion : Bool
  legislatureDeterminedNoDataAvailable : Bool
  deriving Repr, ToJson, FromJson

structure BillContents where
  requireGoalsPurposesObjectives : Bool
  requireDetailedIndicatorsBaselinesAnnualDataAndRemitters : Bool
  informationProtectedBy7056_5And19542 : Bool
  deriving DecidableEq, Repr, ToJson

def legislationRun (x : TaxBill) : Outcome BillContents :=
  ordinaryWhen (x.yearIntroduced ≥ 2020 && (x.createsNewBenefitUnderPart10Or11 || x.createsExemptionFromPart1Taxes))
    (⟨true,!(x.grossIncomeExclusion && x.legislatureDeterminedNoDataAvailable),true⟩)

def legislationLaw (x : TaxBill) : Outcome BillContents → Prop :=
  effectLaw ((x.createsExemptionFromPart1Taxes ∨ x.createsNewBenefitUnderPart10Or11) ∧ 2019 < x.yearIntroduced)
    fun v => v.requireGoalsPurposesObjectives ∧ v.informationProtectedBy7056_5And19542 ∧
      (v.requireDetailedIndicatorsBaselinesAnnualDataAndRemitters ↔
        ¬x.grossIncomeExclusion ∨ ¬x.legislatureDeterminedNoDataAvailable)

theorem legislation_agrees (x : TaxBill) (y : Outcome BillContents) :
    legislationRun x = y ↔ legislationLaw x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨g,i,p⟩; rw [BillContents.mk.injEq,bool_equivalence _ i]; simp; grind

def legislation : Rule := rule legislationLaw legislationRun legislation_agrees ⟨2025,true,false,true,true⟩

structure ESignature where
  countyAuthorizedBOEForm : Bool
  authenticatedByApprovedMethod : Bool
  electronicSignatureUnderCivilCode : Bool
  chosenByTaxpayer : Bool
  signatureBlockContainsFullPerjuryDeclaration : Bool
  reasonableCostCents : Nat
  deriving Repr, ToJson, FromJson

structure Acceptance where
  countiesMustAdoptNecessaryProcedures : Bool
  signatureMayBeUsed : Bool
  mustAcceptWithSameLegalEffect : Bool
  reasonableFeePermittedCents : Option Nat
  deriving DecidableEq, Repr, ToJson

def allowedForm (x : ESignature) := x.countyAuthorizedBOEForm && x.authenticatedByApprovedMethod &&
  x.electronicSignatureUnderCivilCode && x.signatureBlockContainsFullPerjuryDeclaration

def mustAccept (x : ESignature) := x.chosenByTaxpayer && allowedForm x

def esignRun (x : ESignature) : Outcome Acceptance :=
  ordinaryWhen (true)
    (⟨true,allowedForm x,mustAccept x,if mustAccept x then some x.reasonableCostCents else none⟩)

def esignLaw (x : ESignature) : Outcome Acceptance → Prop :=
  effectLaw (True)
    fun v => v.countiesMustAdoptNecessaryProcedures ∧
      (v.signatureMayBeUsed ↔ x.signatureBlockContainsFullPerjuryDeclaration ∧ x.electronicSignatureUnderCivilCode ∧
        x.authenticatedByApprovedMethod ∧ x.countyAuthorizedBOEForm) ∧
      (v.mustAcceptWithSameLegalEffect ↔ v.signatureMayBeUsed ∧ x.chosenByTaxpayer) ∧
      v.reasonableFeePermittedCents = if v.mustAcceptWithSameLegalEffect then some x.reasonableCostCents else none

theorem esign_agrees (x : ESignature) (y : Outcome Acceptance) :
    esignRun x = y ↔ esignLaw x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,b,c,d⟩
    rw [Acceptance.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    simp [allowedForm,mustAccept]; grind

def esign : Rule := rule esignLaw esignRun esign_agrees ⟨true,true,true,true,true,250⟩

structure PropertyStatement where
  taxablePersonalCostExcludingPart13HomesDollars : Nat
  ownsPersonalOrRealProperty : Bool
  requestedByAssessor : Bool
  prepaidProperAddressUSPSPostmarkStamp : Option Nat
  genuinePrivateCourierEnvelopeCertifiedStamp : Option Nat
  deriving Repr, ToJson, FromJson


def statementRun (x : PropertyStatement) : Outcome (Bool × Option Nat) :=
  ordinaryWhen (!(x.prepaidProperAddressUSPSPostmarkStamp.isSome && x.genuinePrivateCourierEnvelopeCertifiedStamp.isSome))
    ((x.taxablePersonalCostExcludingPart13HomesDollars ≥ 100000 ||
       (x.ownsPersonalOrRealProperty && x.requestedByAssessor),
      x.prepaidProperAddressUSPSPostmarkStamp.orElse fun _ => x.genuinePrivateCourierEnvelopeCertifiedStamp))

def statementLaw (x : PropertyStatement) : Outcome (Bool × Option Nat) → Prop :=
  effectLaw (x.prepaidProperAddressUSPSPostmarkStamp = none ∨ x.genuinePrivateCourierEnvelopeCertifiedStamp = none)
    fun v => (v.1 ↔ (x.requestedByAssessor ∧ x.ownsPersonalOrRealProperty) ∨
       99999 < x.taxablePersonalCostExcludingPart13HomesDollars) ∧
      v.2 = (if x.prepaidProperAddressUSPSPostmarkStamp = none then
        x.genuinePrivateCourierEnvelopeCertifiedStamp else x.prepaidProperAddressUSPSPostmarkStamp)

theorem statement_agrees (x : PropertyStatement) (y : Outcome (Bool × Option Nat)) :
    statementRun x = y ↔ statementLaw x y := by
  apply effect_agrees
  · cases x.prepaidProperAddressUSPSPostmarkStamp <;> cases x.genuinePrivateCourierEnvelopeCertifiedStamp <;> simp
  · rintro ⟨a,b⟩
    rw [Prod.mk.injEq,bool_equivalence _ a]
    cases x.prepaidProperAddressUSPSPostmarkStamp <;> simp <;> grind

def statement : Rule := rule statementLaw statementRun statement_agrees ⟨100000,true,false,some 20250401,none⟩

structure MotorRetailer where
  mustPayDMV6295 : Bool
  priorAllGrossCents : Nat
  priorRegistrableRetailCents : Nat
  includedTruckMountedOrPermanentlyTowableRVOrParkTrailerCents : Nat
  deriving Repr, ToJson, FromJson


def dealerRun (x : MotorRetailer) : Outcome Bool :=
  ordinaryWhen (x.mustPayDMV6295 && x.priorRegistrableRetailCents ≤ x.priorAllGrossCents)
    (decide (4*(x.priorRegistrableRetailCents-x.includedTruckMountedOrPermanentlyTowableRVOrParkTrailerCents)
      > 3*x.priorAllGrossCents))

def dealerLaw (x : MotorRetailer) : Outcome Bool → Prop :=
  effectLaw (x.priorAllGrossCents ≥ x.priorRegistrableRetailCents ∧ x.mustPayDMV6295)
    fun v => v ↔ 75*x.priorAllGrossCents + 100*x.includedTruckMountedOrPermanentlyTowableRVOrParkTrailerCents <
        100*x.priorRegistrableRetailCents

theorem dealer_agrees (x : MotorRetailer) (y : Outcome Bool) :
    dealerRun x = y ↔ dealerLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; omega

def dealer : Rule := rule dealerLaw dealerRun dealer_agrees ⟨true,1000000,850001,100000⟩

theorem no_relief_at_exactly_three_quarters :
    dealerRun ⟨true,1000000,850000,100000⟩ = .ordinary false := by decide +kernel

end TaxLaw.CheckCalifornia.Recent
