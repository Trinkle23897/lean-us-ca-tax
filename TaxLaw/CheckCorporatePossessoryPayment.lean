import TaxLaw.CheckCorporatePredecessor

namespace TaxLaw.CheckCorporate.PollutionFacility
open Lean StatutoryCheck
open California (Date)

structure Property where
  assessment : Date
  possessoryInterest : Bool
  acquiredByOrForPollutionControlFinancingAuthority : Bool
  healthAndSafetyDivision27 : Bool
  assessedPossessoryCents : Nat
  paidPossessoryCents : Nat
  taxIfOwnedByParticipantCents : Nat
  fullCashValueTaxCents : Nat
  deriving Repr, ToJson, FromJson

structure Obligation where
  taxablePossession : Bool
  contractOrLeaseMustRequireParticipantToPayCollectorWithPropertyTax : Bool
  contractDifferenceCents : Nat
  deriving Repr, ToJson, DecidableEq

def lower (q : Property) :=
  q.possessoryInterest && q.healthAndSafetyDivision27 &&
    q.acquiredByOrForPollutionControlFinancingAuthority &&
    q.assessedPossessoryCents < q.taxIfOwnedByParticipantCents

def terms (q : Property) :=
  Obligation.mk
    (q.healthAndSafetyDivision27 && q.acquiredByOrForPollutionControlFinancingAuthority && q.possessoryInterest)
    (lower q) (if lower q then q.fullCashValueTaxCents-q.paidPossessoryCents else 0)

def Contract (q : Property) (v : Obligation) :=
  (v.taxablePossession ↔ q.possessoryInterest ∧ q.acquiredByOrForPollutionControlFinancingAuthority ∧
    q.healthAndSafetyDivision27) ∧
  (v.contractOrLeaseMustRequireParticipantToPayCollectorWithPropertyTax ↔
    v.taxablePossession ∧ q.assessedPossessoryCents < q.taxIfOwnedByParticipantCents) ∧
  (if v.contractOrLeaseMustRequireParticipantToPayCollectorWithPropertyTax then
    v.contractDifferenceCents + min q.paidPossessoryCents q.fullCashValueTaxCents = q.fullCashValueTaxCents
   else v.contractDifferenceCents = 0)

theorem assessment_and_payment (q : Property) (v : Obligation) :
    terms q = v ↔ Contract q v := by
  cases v
  simp [terms,Contract,lower]
  grind

def earlier := "CA:201.5@RTC201.5.1975957"
def current := "CA:201.5@RTC201.5.202571018"
def reconcile := "实缴高于全部现金价值计税额，须核更正后的计税额或溢缴"

def formerAuthority (q : Property) :=
  requireFacts (!lower q || q.paidPossessoryCents ≤ q.fullCashValueTaxCents) reconcile
    (underText earlier current q.assessment (terms q))

def Terms (q : Property) (y : Outcome (Enactment Obligation)) :=
  Supported (lower q → q.paidPossessoryCents ≤ q.fullCashValueTaxCents) reconcile
    (VersionOf (earlier = ·) current q.assessment (Contract q) y) y

theorem facility_payment (q : Property) (y : Outcome (Enactment Obligation)) :
    formerAuthority q = y ↔ Terms q y := by
  apply supported (by simp; grind)
  exact edition (by simp) (assessment_and_payment q) y

def parcel : Property := ⟨⟨2025,1,1⟩,true,true,true,140000,120000,210000,220000⟩
def ownership := rule Terms formerAuthority facility_payment parcel

theorem use_paid_not_assessed :
    (terms parcel).contractDifferenceCents = 100000 ∧
    (terms {parcel with assessedPossessoryCents := 210000}).contractDifferenceCents = 0 := by
  decide +kernel
end TaxLaw.CheckCorporate.PollutionFacility
