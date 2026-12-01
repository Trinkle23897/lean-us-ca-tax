import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)
open Procedure (months)

structure SaleObjection where
  certifiedResolutionFiledWithCollectorBeforeFirstPublicationDate : Bool
  certifiedResolutionFiledWithSupervisorsBeforeFirstPublicationDate : Bool
  revenueDistrict : Bool
  executedChapter8PurchaseProposalFiledWithObjection : Bool
  onlyOption : Bool
  bidCents : Nat
  minimumBidCents : Nat
  writtenChapter8ApplicationToSupervisorsBeforeFirstPublicationDate : Bool
  atBoardApprovedPrice : Bool
  chapter8ProRataDivision : Bool
  deriving Repr, ToJson, FromJson

inductive ObjectionResult where
  | consentSaleCancelsAgencyRightsAndEntitlesToTrustFundShare
  | saleLeavesAgencyLienAndRightsIntact
  | collectorMustHaltSaleAndAgencyRightsProtected
  deriving Repr, ToJson, DecidableEq


def saleConsentRun (x : SaleObjection) : Outcome ObjectionResult :=
  ordinaryWhen (true)
    (if !x.certifiedResolutionFiledWithCollectorBeforeFirstPublicationDate ||
        !x.certifiedResolutionFiledWithSupervisorsBeforeFirstPublicationDate ||
        (x.revenueDistrict && (!x.executedChapter8PurchaseProposalFiledWithObjection ||
          x.onlyOption || x.bidCents < x.minimumBidCents)) then
      .consentSaleCancelsAgencyRightsAndEntitlesToTrustFundShare
    else if !x.revenueDistrict && x.writtenChapter8ApplicationToSupervisorsBeforeFirstPublicationDate &&
        (x.atBoardApprovedPrice || x.chapter8ProRataDivision) then
      .collectorMustHaltSaleAndAgencyRightsProtected
    else .saleLeavesAgencyLienAndRightsIntact)

def saleConsentLaw (x : SaleObjection) : Outcome ObjectionResult → Prop :=
  effectLaw (True)
    fun v => let objection := x.certifiedResolutionFiledWithSupervisorsBeforeFirstPublicationDate ∧
        x.certifiedResolutionFiledWithCollectorBeforeFirstPublicationDate ∧
        (x.revenueDistrict → x.minimumBidCents ≤ x.bidCents ∧ ¬x.onlyOption ∧
          x.executedChapter8PurchaseProposalFiledWithObjection)
      let purchase := (x.chapter8ProRataDivision ∨ x.atBoardApprovedPrice) ∧
        x.writtenChapter8ApplicationToSupervisorsBeforeFirstPublicationDate ∧ ¬x.revenueDistrict
      (objection ∧ purchase ∧ v = .collectorMustHaltSaleAndAgencyRightsProtected) ∨
      (objection ∧ ¬purchase ∧ v = .saleLeavesAgencyLienAndRightsIntact) ∨
      (¬objection ∧ v = .consentSaleCancelsAgencyRightsAndEntitlesToTrustFundShare)

theorem saleConsent_agrees (x : SaleObjection) (y : Outcome ObjectionResult) :
    saleConsentRun x = y ↔ saleConsentLaw x y := by
  apply effect_agrees
  · simp
  · intro v; dsimp; simp; grind

def saleConsent : Rule := rule saleConsentLaw saleConsentRun saleConsent_agrees ⟨true,true,true,true,false,8500,8500,false,false,false⟩


inductive Shipment where
  | postOfficeCancellation
  | postalMissingMarkCountyReceipt
  | independentCourierExteriorSlipOrAirBill
  deriving Repr, ToJson, FromJson, DecidableEq

structure ProceedsClaim where
  interestedPartyFiledWithCounty : Bool
  deedRecorded : Date
  evidence : Shipment
  dateOnEvidence : Date
  sealedProperlyAddressedAndPrepaid : Bool
  irsDesignatedOrCollectorApprovedCourier : Bool
  deriving Repr, ToJson, FromJson


def excessPostRun (x : ProceedsClaim) : Outcome Bool :=
  ordinaryWhen (x.deedRecorded.valid && x.dateOnEvidence.valid &&
    x.interestedPartyFiledWithCounty && x.sealedProperlyAddressedAndPrepaid &&
    (x.evidence != .independentCourierExteriorSlipOrAirBill || x.irsDesignatedOrCollectorApprovedCourier))
    (x.dateOnEvidence.stamp ≤ (months x.deedRecorded 12).stamp)

def excessPostLaw (x : ProceedsClaim) : Outcome Bool → Prop :=
  effectLaw ((x.evidence = .independentCourierExteriorSlipOrAirBill → x.irsDesignatedOrCollectorApprovedCourier) ∧
    x.sealedProperlyAddressedAndPrepaid ∧ x.interestedPartyFiledWithCounty ∧
    x.dateOnEvidence.valid ∧ x.deedRecorded.valid)
    fun v => v ↔ ¬(months x.deedRecorded 12).stamp < x.dateOnEvidence.stamp

theorem excessPost_agrees (x : ProceedsClaim) (y : Outcome Bool) :
    excessPostRun x = y ↔ excessPostLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp

def excessPost : Rule := rule excessPostLaw excessPostRun excessPost_agrees ⟨true,⟨2025,2,3⟩,.postalMissingMarkCountyReceipt,⟨2026,2,3⟩,true,false⟩

end TaxLaw.CheckCalifornia.Recent
