import TaxLaw.SchoolExceptions
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
structure VLF where
  priorFeeAdjustmentWithoutExtraordinaryItems : Nat
  changeFirstYearInOrdinaryCity : Bool
  priorOldArea : Nat
  currentOldArea : Nat
  priorNewArea : Nat
  currentNewArea : Nat
  deriving Repr,ToJson,FromJson
def feePair (q : VLF) :=
  let area := if q.changeFirstYearInOrdinaryCity then (q.priorOldArea,q.currentOldArea)
              else (q.priorNewArea,q.currentNewArea)
  (q.priorFeeAdjustmentWithoutExtraordinaryItems*area.2,area.1)
def licenseFee : Article "CA:97.70" :=
  ⟨direct (fun fyEligible : Nat × Bool × VLF => fyEligible.1≥2006 && fyEligible.2.1)
     (fun q => (feePair q.2.2,California.Date.mk (q.1+1) 1 31,California.Date.mk (q.1+1) 5 31))⟩
def salesAdjustment : Article "CA:97.68" :=
  ⟨direct (fun q : Nat × Nat × Nat × Nat => 2004 ≤ q.1 && q.1 ≤ max q.2.1 q.2.2.1)
    (fun (_, _notificationYear, _additionalYear, countywideAmount) =>
       (countywideAmount,"ERAF to Sales and Use Tax Compensation Fund before VLF §97.70"))⟩
def protectedRepayment : Article "CA:97.69" :=
  ⟨direct (fun q : Nat => decide (q > 0))
    (fun pledged6516_6Delinquent => (pledged6516_6Delinquent,
      "Exclude pledged delinquent/uncollected secured tax and proportionally substitute nondelinquent revenue of pledging schools"))⟩
structure Funding where
  jurisdiction : VLF
  otherVLFAmounts : Nat
  educationFundAfter97_68 : Nat
  protectedPledgesOtherwiseDrawn : Nat
  schoolsAndCollegesNonexcessAvailable : Nat
  pledgerSubstituteAvailable : Nat
  verifiedBasesSpecialCitiesAndReplacements : Bool
  deriving Repr,ToJson,FromJson
structure Entitlement where
  thisJurisdiction : Nat
  inEachOfTwoEqualInstallmentsCents : Nat
  countywideTotal : Nat
  ordinaryERAFCharge : Nat
  ordinarySchoolChargeExceptExcess : Nat
  replaceWithCurrentFromPledgers : Nat
  deriving Repr,ToJson,DecidableEq
def remittance (fee : Nat) (q : Funding) : Entitlement :=
  let total := fee+q.otherVLFAmounts
  ⟨fee,50*fee,total,min q.educationFundAfter97_68 total,
    total-q.educationFundAfter97_68,q.protectedPledgesOtherwiseDrawn⟩
theorem substitute_only (fee : Nat) (q : Funding) :
    let s := remittance fee q
    s.ordinaryERAFCharge+s.ordinarySchoolChargeExceptExcess = s.countywideTotal ∧
      2*s.inEachOfTwoEqualInstallmentsCents = 100*s.thisJurisdiction := by
  simp only [remittance]
  omega
def fees (q : Funding) : Except String Entitlement := do
  let (u,v) := feePair q.jurisdiction
  let ans := remittance (u/v) q
  if !q.verifiedBasesSpecialCitiesAndReplacements || v == 0 || u % v != 0 ||
    ans.ordinarySchoolChargeExceptExcess > q.schoolsAndCollegesNonexcessAvailable ||
    q.protectedPledgesOtherwiseDrawn > min q.pledgerSubstituteAvailable ans.countywideTotal then
    throw "Verify gross assessments for the same boundaries, eligible schools, rounding, debt pledges and replacement availability."
  return ans
def cityChange (first : Bool) : Funding :=
  ⟨⟨440000,first,800000000,880000000,1000000000,1040000000⟩,1500000,1960000,10000,300000,20000,true⟩
end TaxLaw.Allot
