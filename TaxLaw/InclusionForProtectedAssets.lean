import TaxLaw.FailedDeferralTerms
namespace TaxLaw.RetirementLaw
open Lean
/-- One asset subject to a proved §409A(b) trigger. Enter the amount
    recognized this year under §83, not the face amount of unvested
    property. Keep disjoint property and plan amounts. -/
inductive SetAside where
  | offshore (terms : Reserve)
  | financial (terms : FinancialRestriction)
  | restricted (terms : Protection)
  deriving Repr, ToJson, FromJson

def onDate : SetAside → Option Property
  | .offshore x => reservedAbroad x
  | .financial x => linkedToHealth x
  | .restricted x =>
      (protectedAssets x).map (fun ok => if ok then .deemedOn x.status.day else .outsideClause)

def restrictedAssets : SetAside → Bool
  | .restricted _ => true
  | _ => false

structure AssetIncome where
  setAside : SetAside
  recognizedUnder83ThisYearIfDeemedTransferred : Nat
  remainsSetAsideSubjectToRule : Bool
  increaseOrEarningsNotPreviouslyIncluded : Nat
  separatelyRecognizedIncreaseThisYear : Nat
  employerIncomeTaxPaymentUnder409Ab3C : Nat
  amountsAndAnyOverlapsVerified : Bool
  deriving Repr, ToJson, FromJson

structure PropertyCharge where
  additionalTransfer : Nat
  newlyRecognizedProperty : Nat
  employerPaymentAlsoTaxedAndNondeductible : Nat
  deriving DecidableEq, Repr, ToJson

def hasReached : Property → Bool
  | .outsideClause => false
  | .deemedOn d => d.year ≤ 2025

def annualAddition (p : AssetIncome) (a : Property) :=
  if p.remainsSetAsideSubjectToRule && hasReached a then p.increaseOrEarningsNotPreviouslyIncluded else 0

def onAssets (p : AssetIncome) (a : Property) :=
  let paid := if restrictedAssets p.setAside && hasReached a then p.employerIncomeTaxPaymentUnder409Ab3C else 0
  let base := if hasReached a then p.recognizedUnder83ThisYearIfDeemedTransferred
                                      + p.separatelyRecognizedIncreaseThisYear else 0
  PropertyCharge.mk (annualAddition p a) base paid

def propertyIncome (p : AssetIncome) : Option PropertyCharge := do
  let a ← onDate p.setAside
  let v := onAssets p a
  if p.amountsAndAnyOverlapsVerified && p.separatelyRecognizedIncreaseThisYear ≤ v.additionalTransfer &&
        p.employerIncomeTaxPaymentUnder409Ab3C == v.employerPaymentAlsoTaxedAndNondeductible then some v
  else none

def Additions (p : AssetIncome) (v : PropertyCharge) :=
  p.amountsAndAnyOverlapsVerified ∧
  p.separatelyRecognizedIncreaseThisYear ≤ v.additionalTransfer ∧
  v.employerPaymentAlsoTaxedAndNondeductible = p.employerIncomeTaxPaymentUnder409Ab3C ∧
  ∃ a, onDate p.setAside = some a ∧
    v.additionalTransfer = (if p.remainsSetAsideSubjectToRule ∧ hasReached a
                            then p.increaseOrEarningsNotPreviouslyIncluded else 0) ∧
    v.newlyRecognizedProperty = (if hasReached a then p.recognizedUnder83ThisYearIfDeemedTransferred
                                                 + p.separatelyRecognizedIncreaseThisYear else 0) ∧
    (v.employerPaymentAlsoTaxedAndNondeductible > 0 → hasReached a ∧ restrictedAssets p.setAside)

theorem additions_and_tax_reimbursement (p : AssetIncome) (v : PropertyCharge) :
    propertyIncome p = some v ↔ Additions p v := by
  cases v
  cases h : onDate p.setAside <;>
    simp [propertyIncome,onAssets,annualAddition,Additions,h] <;> grind

def employerGrossUp : AssetIncome :=
  ⟨.restricted (beforePeriod true),17500,true,2500,2500,5000,true⟩
end TaxLaw.RetirementLaw
