import TaxLaw.SharesHeldByTrusts
namespace TaxLaw.SubSLaw
open Lean
/-- One substantially separate share and one issuer. Election
    measured from the controlling date in §1.1361-1(j)(6)(iii).
    Use ordinary dates without extensions or special relief.
    Failure date of the income rule is the first day of the
    taxable year after the first failure year. -/
structure QSST where
 domesticOneShare : Bool
 initiallySingleBeneficiary : Bool
 corpusOnlyToThatBeneficiary : Bool
 interestEndsAtEarlierDeathOrTrustEnd : Bool
 allAssetsOnLifetimeTermination : Bool
 initiallyAllIncomeCurrentOneUSIndividual : Bool
 beneficiaryOrRepresentativeByIssuer : Bool
 start : California.Date
 filed : California.Date
 today : California.Date
 successorRefusedInPrescribedForm : Bool
 revokedWithConsent : Bool
 termsFailed : Option Nat
 firstYearAfterIncomeFailure : Option Nat
 trustDisposed : Bool
 datesAndProceduralDetailsChecked : Bool
 deriving Repr,FromJson,ToJson
def qsTerm (x : QSST) :=
 x.domesticOneShare && x.initiallySingleBeneficiary && x.corpusOnlyToThatBeneficiary &&
 x.interestEndsAtEarlierDeathOrTrustEnd && x.allAssetsOnLifetimeTermination &&
 x.initiallyAllIncomeCurrentOneUSIndividual
def trustCut (x : QSST) := California.Statute.plusDays 15 (ISO.afterMonths x.start 2)
def trustDates (x : QSST) :=
 x.datesAndProceduralDetailsChecked && x.start.valid && x.filed.valid && x.today.valid &&
 (ISO.afterMonths x.start 2).valid && (trustCut x).valid && x.start.stamp≤x.filed.stamp
def stillQualified (x : QSST) :=
 qsTerm x && x.beneficiaryOrRepresentativeByIssuer && x.filed.stamp≤(trustCut x).stamp &&
 x.start.stamp≤x.today.stamp && !x.successorRefusedInPrescribedForm && !x.revokedWithConsent &&
 !x.termsFailed.any (· ≤x.today.stamp) && !x.firstYearAfterIncomeFailure.any (· ≤x.today.stamp)
/-- First flag includes deemed ownership of this stock for §678(a).
    Second attributes the disposition for §§465 and 469. -/
def trustShares (x : QSST) :=
 if trustDates x then some (stillQualified x, stillQualified x && x.trustDisposed) else none
theorem income_grace_not_terms (x : QSST) (v : Bool × Bool) :
 trustShares x=some v ↔ trustDates x ∧
 (v.1=true ↔ qsTerm x ∧ x.beneficiaryOrRepresentativeByIssuer ∧
  x.start.stamp≤x.today.stamp ∧ x.filed.stamp≤(trustCut x).stamp ∧
  ¬x.successorRefusedInPrescribedForm ∧ ¬x.revokedWithConsent ∧
  (∀ d,x.termsFailed=some d → x.today.stamp<d) ∧
  (∀ d,x.firstYearAfterIncomeFailure=some d → x.today.stamp<d)) ∧
 (v.2=true ↔ v.1 ∧ x.trustDisposed) := by
 rcases v with ⟨a,b⟩
 have clear (date : Option Nat) :
   date.any (· ≤x.today.stamp)=false ↔ ∀ d,date=some d → x.today.stamp<d:=by cases date <;>simp
 have z : a=stillQualified x ↔ (a=true ↔ stillQualified x=true) := by cases a <;>simp
 have short : trustShares x=some (a,b) ↔ trustDates x ∧ a=stillQualified x ∧
    (b=true ↔ a ∧ x.trustDisposed) := by simp [trustShares];grind
 rw [short,z]
 simp [stillQualified,clear,and_assoc,and_left_comm,and_comm]
def beforeChange (terms : Bool) : QSST :=
 ⟨true,true,true,true,true,true,true,⟨2023,3,1⟩,⟨2023,5,16⟩,⟨2025,12,1⟩,false,false,
  if terms then some 20251201 else none,some 20260101,true,true⟩
end TaxLaw.SubSLaw
