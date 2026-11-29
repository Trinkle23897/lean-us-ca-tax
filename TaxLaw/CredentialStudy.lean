import TaxLaw.ClassroomUse
namespace TaxLaw.ExclusionLaw
open Lean
inductive FurtherStudy where
 | requiredTuitionFeesBooksSuppliesEquipment
 | specialNeedsServiceBySpecialNeedsBeneficiary
 | qualifyingComputerInternet (primarilyBeneficiaryWhileEnrolled : Bool)
 | sportsGameOrHobbySoftware (primarilyBeneficiaryWhileEnrolled predominantlyEducational : Bool)
 | reasonableRoomBoard (eligible25Ab3 : Bool) (institutionalCostAllowance ownedOrOperatedInvoice : Nat)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def furtherStudy (p : FurtherStudy × Nat) := match p.1 with
 | .qualifyingComputerInternet false | .sportsGameOrHobbySoftware false _ |
   .sportsGameOrHobbySoftware _ false | .reasonableRoomBoard false .. | .other => 0
 | .reasonableRoomBoard true cost bill => min p.2 (max cost bill)
 | _ => p.2

-- Attendance at a designated eligible institution established.
-- Enter invoice zero if not in institution-owned/operated housing.
theorem account_expenses (x : FurtherStudy × Nat) (v : Nat) :
 some (furtherStudy x)=some v ↔ match x.1 with
 | .requiredTuitionFeesBooksSuppliesEquipment | .specialNeedsServiceBySpecialNeedsBeneficiary => v=x.2
 | .qualifyingComputerInternet b => v=(if b then x.2 else 0)
 | .sportsGameOrHobbySoftware b h => v=(if b ∧ h then x.2 else 0)
 | .reasonableRoomBoard h c i => v=(if h then max (min c x.2) (min i x.2) else 0)
 | .other => v=0 := by
 cases h : x.1 <;> simp [furtherStudy,h] <;> grind

inductive CredentialID where
 | industryAccreditedICEorNCCAorANSI | industryCOOL | industrySecretaryConsultingLabor
 | federalRegisteredApprenticeship | occupationalLicenseOrItsCondition
 | wioa3program122 | other
 deriving Repr,ToJson,FromJson,DecidableEq
inductive CourseList where
 | wioa122d | weamsOrSuccessor | reputableExamOrganizationRecognizesPrep | secretaryLabor | unlisted
 deriving Repr,ToJson,FromJson,DecidableEq
inductive EntryCost where
 | qualifyingAttendanceAs529e3A | requiredTestingObtainOrRetain | requiredContinuingMaintain | other
 deriving Repr,ToJson,FromJson,DecidableEq
structure Credentialing where
  award : CredentialID
  training : CourseList
  costType : EntryCost
  distribution : California.Date
  netCost : Nat
  deriving Repr,ToJson,FromJson
def recognized (ca : Bool) (p : Credentialing) : Option Nat :=
 if !p.distribution.valid then none else
 let ok:=p.costType == .requiredTestingObtainOrRetain || p.costType == .requiredContinuingMaintain ||
   (p.costType == .qualifyingAttendanceAs529e3A && p.training != .unlisted)
 some (if !ca && p.distribution.stamp>20250704 && p.award != .other && ok then p.netCost else 0)
abbrev CredentialExpense (p : Credentialing) :=
 p.award≠.other ∧ p.costType≠.other ∧
   (p.costType=.qualifyingAttendanceAs529e3A → p.training≠.unlisted)
theorem qualified_status (ca : Bool) (p : Credentialing) (v : Nat) :
 recognized ca p=some v ↔ p.distribution.valid ∧
 v=(if CredentialExpense p ∧ ¬ca ∧ 20250705≤p.distribution.stamp then p.netCost else 0) := by
 unfold CredentialExpense
 cases h : p.costType <;> simp [recognized,h] <;> grind
def exam (k : EntryCost) : Credentialing :=
 ⟨.occupationalLicenseOrItsCondition,.unlisted,k,⟨2025,7,5⟩,1850⟩

structure Vocational where
 year : Nat
 requiredFeesBooksSuppliesOrEquipmentRegisteredCertifiedApprenticeship : Nat
 onPrincipalOrInterest221dOfBeneficiaryOrSibling : Nat
 priorCountedForThatBorrowerLifetime : Nat
 forSibling152d2B : Bool
 deriving Repr,ToJson,FromJson
def skills (ca : Bool) (x : Vocational) : Option (Nat × Nat) :=
 if x.year<2019 || x.priorCountedForThatBorrowerLifetime>10000 then none
 else if ca && x.year<2021 then some (0,0)
 else
   let n:=min x.onPrincipalOrInterest221dOfBeneficiaryOrSibling (10000-x.priorCountedForThatBorrowerLifetime)
   some (n+x.requiredFeesBooksSuppliesOrEquipmentRegisteredCertifiedApprenticeship,
         if x.forSibling152d2B then n else 0)
theorem individual_borrower (ca : Bool) (x : Vocational) (v : Nat × Nat) :
 skills ca x=some v ↔
 x.year≥2019 ∧ x.priorCountedForThatBorrowerLifetime≤10000 ∧
 (if ca ∧ x.year≤2020 then v=(0,0)
 else
  let n:=v.1-x.requiredFeesBooksSuppliesOrEquipmentRegisteredCertifiedApprenticeship
  x.requiredFeesBooksSuppliesOrEquipmentRegisteredCertifiedApprenticeship≤v.1 ∧
  n+x.priorCountedForThatBorrowerLifetime=min 10000
      (x.priorCountedForThatBorrowerLifetime+x.onPrincipalOrInterest221dOfBeneficiaryOrSibling) ∧
  v.2=(if x.forSibling152d2B then n else 0)) := by
 cases v;simp [skills];grind
def siblingPayment (year : Nat) : Vocational := ⟨year,0,3100,8300,true⟩
end TaxLaw.ExclusionLaw
