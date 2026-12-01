import TaxLaw.StatutoryCheck
import TaxLaw.InterestInstruments

namespace TaxLaw.CheckFederalDebtRestrictions
open Lean StatutoryCheck

-- Dates are Gregorian YYYYMMDD. A reissuance uses its deemed
-- issue date. Foreign-market terms pertain only to the former
-- §163(f)(2)(A)(iv), preserved through March 18, 2012.
inductive Recording where
  | bearer | registered | bookEntry | dematerializedOrApprovedBookEntry
  deriving Repr, DecidableEq, ToJson, FromJson

structure Issue where
  date : Nat
  naturalPersonIssuer : Bool
  publicOfferingType : Bool
  maturityOverOneYearAtIssue : Bool
  oldForeignTargetingArrangements : Bool
  bearerPayableOnlyOutsideUSAndPossessions : Bool
  oldBearerLegendCompliant : Bool
  effectiveRegulatedAvoidanceTypeFrom : Option Nat
  registration : Recording
  deriving Repr, ToJson, FromJson

def exceptedOldBearer (x : Issue) :=
  x.date ≤ 20120318 && x.oldForeignTargetingArrangements &&
    x.bearerPayableOnlyOutsideUSAndPossessions && x.oldBearerLegendCompliant

def registrationBar (x : Issue) :=
  19821231 < x.date && Interest.formBar
    ⟨x.naturalPersonIssuer,x.publicOfferingType && !(exceptedOldBearer x),
      x.maturityOverOneYearAtIssue,x.effectiveRegulatedAvoidanceTypeFrom.any (· < x.date),
      x.registration != .bearer⟩

def requiredFormMissing (x : Issue) : Prop :=
  x.registration = .bearer ∧ x.date ≥ 19830101 ∧ x.naturalPersonIssuer = false ∧
    ((x.publicOfferingType ∧ x.maturityOverOneYearAtIssue ∧ exceptedOldBearer x = false) ∨
      ∃ d ∈ x.effectiveRegulatedAvoidanceTypeFrom, x.date > d)

theorem registration (x : Issue) (yearEnd : x.date ≤ 19821231 ∨ 19830101 ≤ x.date) :
    registrationBar x = true ↔ requiredFormMissing x := by
  cases e : x.effectiveRegulatedAvoidanceTypeFrom <;>
    simp [registrationBar,Interest.formBar,Interest.needsRegistration,requiredFormMissing,e] <;> grind

inductive Underlying where
  | issuerOrRelated | otherHeldByIssuerOrRelated | dealerHeldInDealerCapacity | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure Corporation where
  issued : Nat
  issuerOrRelatedDealer475 : Bool
  shares : Underlying
  mandatoryOrIssuerSubstantialPaymentConversion : Bool
  mandatoryOrIssuerSubstantialValueReference : Bool
  substantialHolderOptionNearlyCertain : Bool
  reasonablyExpectedEquivalentArrangement : Bool
  continuouslyBindingOrRulingOrPublicNotice19970608 : Bool
  deriving Repr, ToJson, FromJson

def terms (q : Corporation) : Interest.EquityPayment :=
  ⟨q.issued > 19970608 && !q.continuouslyBindingOrRulingOrPublicNotice19970608,
   q.shares == .issuerOrRelated,
   q.issued > 20041003 && (q.shares == .otherHeldByIssuerOrRelated || q.shares == .dealerHeldInDealerCapacity),
   q.mandatoryOrIssuerSubstantialPaymentConversion || q.mandatoryOrIssuerSubstantialValueReference,
   q.substantialHolderOptionNearlyCertain,q.reasonablyExpectedEquivalentArrangement,
   q.issuerOrRelatedDealer475 && q.shares == .dealerHeldInDealerCapacity⟩

def prohibited (q : Corporation) : Prop :=
  (q.mandatoryOrIssuerSubstantialPaymentConversion ∨ q.mandatoryOrIssuerSubstantialValueReference ∨
   q.substantialHolderOptionNearlyCertain ∨ q.reasonablyExpectedEquivalentArrangement) ∧
  q.continuouslyBindingOrRulingOrPublicNotice19970608 = false ∧
  ((q.issued > 19970608 ∧ q.shares = .issuerOrRelated) ∨
   (q.issued > 20041003 ∧
     (q.shares = .otherHeldByIssuerOrRelated ∨
       (q.shares = .dealerHeldInDealerCapacity ∧ q.issuerOrRelatedDealer475 = false))))

theorem conversion_or_reference (q : Corporation) :
    Interest.equityBar (terms q) = true ↔ prohibited q := by
  simp [terms,Interest.equityBar,prohibited]
  grind

noncomputable def exchange (q : Corporation) (v : Nat) : Nat × Nat := by
  classical
  exact if prohibited q then (0,if q.shares = .issuerOrRelated then 0 else v) else (v,0)

theorem unrelated_basis (q : Corporation) (v : Nat) :
    Interest.equityInterest (terms q) v 0 = exchange q v := by
  have h := conversion_or_reference q
  have k : (terms q).issuerOrRelatedShares = (q.shares == .issuerOrRelated) := rfl
  unfold Interest.equityInterest exchange
  grind

def note : Corporation :=
  ⟨20041004,true,.otherHeldByIssuerOrRelated,false,false,true,false,false⟩

theorem outside_and_dealer_shares :
    Interest.equityInterest (terms note) 1000 400 = (0,1400) ∧
    Interest.equityInterest (terms {note with shares := .dealerHeldInDealerCapacity}) 1000 400 = (1000,400) ∧
    Interest.equityInterest (terms {note with shares := .issuerOrRelated}) 1000 400 = (0,400) ∧
    Interest.equityInterest (terms {note with issued := 20041003}) 1000 400 = (1000,400) := by
  decide +kernel

end TaxLaw.CheckFederalDebtRestrictions
