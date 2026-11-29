import TaxLaw.AnnualHomeTax
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
inductive Ground where
  | appealed1975 | original1975 | established (enrolledYear : Nat) | corrected (correctedYear : Nat)
  | inProgress (currentRollYear : Nat) | completed (rollYear : Nat)
  deriving Repr, ToJson, FromJson
def period (g : Ground) (year : Nat) : Bool :=
  match g with
  | .appealed1975 => false
  | .original1975 => year ≤ 1980
  | .established y | .corrected y | .completed y => y ≤ year && year ≤ y+3
  | .inProgress y => year == y
structure Filed where
  reason : Ground
  year : Nat
  validOrdinaryEqualizationProcedure : Bool
  finalDecisionOnApplicationIncluding620Or1605 : Bool
  deriving Repr, ToJson, FromJson
def canApply (x : Filed) := period x.reason x.year && x.validOrdinaryEqualizationProcedure &&
  !x.finalDecisionOnApplicationIncluding620Or1605
def appeals : Article "CA:80" :=
  ⟨onFacts (fun x : Filed => (canApply x, "Reduction from appeal year forward. New §51 valuation challenge preserved."))⟩
def newBase : Ground → Bool | .established _ | .completed _ => true | _ => false
def valueHearing : Article "CA:81" :=
  ⟨direct (fun x : Filed => canApply x && newBase x.reason)
    (fun _ => "May establish proper non-1975 base for the current assessment")⟩
def underConstruction : Article "CA:82" :=
  ⟨direct (fun x : Filed => match x.reason with | .inProgress _ | .completed _ => true | _ => false) canApply⟩
def reportChange : Article "CA:90" :=
  ⟨direct (fun reportable : Bool => reportable) (fun _ => "Report ownership change to assessor under Article 2.5")⟩
theorem finish_appeal (year lag : Nat) (h : 0 < lag) :
    period (.inProgress year) (year+lag) = false ∧
      (period (.completed year) (year+lag) = true ↔ lag ≤ 3) := by
  simp only [period]; grind

def toAgency : Article "CA:175" :=
  ⟨onFacts (fun deedEffectiveAppropriateProceedingInvalid : Date × Date × Option Date × Bool =>
    let (d,e,on,invalid) := deedEffectiveAppropriateProceedingInvalid
    let cutoff := months (later d e) 12
    (cutoff,!(invalid && on.any (fun (day : Date) => day.stamp ≤ cutoff.stamp))))⟩
def fromAgency : Article "CA:177" :=
  ⟨direct (fun deedWithinFiveOfSaleRecordedShorter : Bool × Date × Option Date =>
     !deedWithinFiveOfSaleRecordedShorter.1)
    (fun p => let ceiling := months (later p.2.1 ⟨1954,6,1⟩) 12
       (min ceiling.stamp (p.2.2.getD ceiling).stamp,"Proceeding or defense. CCP §§351–358 excluded."))⟩
def specialLandfill : Article "CA:170.1" :=
  ⟨direct (fun chiquitaFeetChangePaidHigher : Nat × Int × Bool => chiquitaFeetChangePaidHigher.1 ≤ 26400)
    (fun x => (California.Date.mk 2022 1 1,x.2.1,x.2.2,
      "Reassess event decline. Notify amount and, if paid higher, availability of refund claim with auditor-controller."))⟩
def unrest : Article "CA:171" :=
  ⟨direct (fun noArrearsHomeQualifiedAndClaimHardshipProofWhen : Bool × Bool × Bool × Bool × Date =>
    let (priorCurrent,eligibleProof,swornZone,otherFinding,_) := noArrearsHomeQualifiedAndClaimHardshipProofWhen
    priorCurrent && eligibleProof && (swornZone || otherFinding))
    (fun p => (p.2.2.2.2.year < 1994,"1992-93 only. Suspend collection and penalties until 1994. Allow prior interest and penalty refund claim."))⟩
structure Destroyed where
  yearLoss : Nat
  governorDisaster : Bool
  valueBefore : Nat
  costRepair : Nat
  insuranceTotalLoss : Bool
def replacementAvailable (x : Destroyed) := x.governorDisaster && x.yearLoss ≥ 1982 &&
    (x.insuranceTotalLoss || x.costRepair > x.valueBefore)
def destroyedMobile : Article "CA:172" := ⟨onFacts replacementAvailable⟩
structure Replacement where
  original : Destroyed
  ownerComparableAndApprovedWithDocumentation : Bool
  oldLocallyTaxed : Bool
  newLocallyTaxed : Bool
  newLocalTaxAtOriginalValueCents : Nat
  sameLicenseCeilingCents : Nat
  priorYearApplicablePropertyPaidOrFeesDueCents : Nat
  normalReplacementCents : Nat
def ceiling (x : Replacement) :=
  if x.oldLocallyTaxed != x.newLocallyTaxed then x.priorYearApplicablePropertyPaidOrFeesDueCents
  else if x.newLocallyTaxed then x.newLocalTaxAtOriginalValueCents else x.sameLicenseCeilingCents
def replacementLimit (x : Replacement) :=
  if x.ownerComparableAndApprovedWithDocumentation && replacementAvailable x.original then
    min (ceiling x) x.normalReplacementCents else x.normalReplacementCents
def replacement : Article "CA:172.1" := ⟨onFacts replacementLimit⟩
theorem relief_no_increase (x : Replacement) : replacementLimit x ≤ x.normalReplacementCents := by
  unfold replacementLimit; split <;> omega
end TaxLaw.Parcel
