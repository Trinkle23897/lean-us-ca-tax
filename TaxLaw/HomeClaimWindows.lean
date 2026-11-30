import TaxLaw.ExemptionComponents
import TaxLaw.HouseClaimTime

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open ParcelClaims
namespace LienClaimFormat
deriving instance Repr, ToJson, FromJson for Defect
end LienClaimFormat

structure HomeTitle where
  boardInformationNameAndAddress : Bool
  ownedAndOccupiedOnLien : Bool
  ownsAndIntendsNextLien : Bool
  exemptionGrantedSince1974 : Bool
  titleChanged : Bool
  otherwiseEligible218 : Bool
  lienOccupancy : Realty.Occupation
  exemptionLost : Bool
  deriving Repr, ToJson, FromJson
def HomeTitle.rows (c : HomeTitle) : List EstimateLine :=
  [metTest (c.boardInformationNameAndAddress && (c.ownedAndOccupiedOnLien || c.ownsAndIntendsNextLien)),
   taxLine (carry (c.exemptionGrantedSince1974,c.titleChanged,c.otherwiseEligible218,c.lienOccupancy))
     "Prior homeowners' exemption continues.",
   taxLine c.exemptionLost "Owner may submit a fresh claim as a new owner."]

-- Deemed filing and adjusted dates incorporate office closures and mailing rules.
structure PositionOnRoll where
  lien : Date
  firstEligible : Date
  februaryDeadline : Date
  filed : Date
  filedByFive : Bool
  homeowner : Bool
  rejectedChurchOrReligionNotification : Option Date
  newOrPreviouslyExemptVeteranTimelyRejected : Bool
  veteranNotice : Option Date
  deriving Repr, ToJson, FromJson
namespace PositionOnRoll
def byFive (c : PositionOnRoll) :=
  c.filed.valid && c.februaryDeadline.valid &&
    (c.filed.stamp < c.februaryDeadline.stamp ||
      (c.filed.stamp == c.februaryDeadline.stamp && c.filedByFive))
def inWindow (d start last : Date) :=
  d.valid && start.valid && last.valid && start.stamp ≤ d.stamp && d.stamp ≤ last.stamp
def rows (c : PositionOnRoll) : List EstimateLine :=
  let alt := c.rejectedChurchOrReligionNotification
  let endWelfare := California.Statute.plusDays 15 (alt.getD c.lien)
  [taxLine (!c.homeowner && c.lien.valid && c.lien.stamp ≤ c.filed.stamp && c.byFive) "Within general affidavit window.",
   taxLine (c.homeowner && c.firstEligible.valid && c.firstEligible.stamp ≤ c.filed.stamp && c.byFive) "Within ordinary homeowner window.",
   quarterDate (alt.any Date.valid) endWelfare ++
     taxLine (alt.any (fun n => inWindow c.filed n endWelfare)) "Within alternative welfare filing window."]
def homeAlternative (c : PositionOnRoll) :=
  lastAlternative c.newOrPreviouslyExemptVeteranTimelyRejected
    (c.lien.valid && c.veteranNotice.all Date.valid) c.homeowner c.veteranNotice
    ⟨c.lien.year+1,1,1⟩
def vetRows (c : PositionOnRoll) : List EstimateLine :=
  let endHome := c.homeAlternative
  [taxLine (endHome.any (fun d => c.firstEligible.stamp ≤ c.filed.stamp &&
      inWindow c.filed (c.veteranNotice.getD c.lien) d)) "File for homeowners' exemption after rejection.",
   taxLine c.newOrPreviouslyExemptVeteranTimelyRejected "Assessor must notify applicant of rejection and 15-day period." ++
     quarterDate endHome.isSome (endHome.getD c.lien)]
end PositionOnRoll

def defectiveClaimRows (c : ParcelClaims.Defect) : List EstimateLine :=
  let ceiling := extensionCeiling c
  [taxLine ceiling.isSome "Assessor may grant a reasonable extension to correct the defect.",
   quarterDate ceiling.isSome (ceiling.getD c.original) ++
     taxLine (ceiling.isSome && c.noReasonableNoticeBeforeSixMonths)
       "Extend the permissible period within the three-month ceiling."]

structure LateOwnerClaim where
  dates : PositionOnRoll
  adjustedDecemberTen : Date
  qualifiedAffidavitNoTimelyRelief : Bool
  fullValueCents : Nat
  secondChosen : Bool
  firstPaidByDecemberTen : Bool
  secondPaidByDecemberTen : Bool
  taxReductionCents : Nat
  secondDueCents : Nat
  submittedToAuditor : Bool
  deriving Repr, ToJson, FromJson
namespace LateOwnerClaim
def late (c : LateOwnerClaim) :=
  c.qualifiedAffidavitNoTimelyRelief && c.dates.februaryDeadline.valid && !c.dates.byFive &&
    PositionOnRoll.inWindow c.dates.filed c.dates.firstEligible c.adjustedDecemberTen
def mayUseSecond (c : LateOwnerClaim) :=
  c.late && c.dates.filed.stamp > (⟨c.dates.lien.year,11,15⟩ : Date).stamp
def onSecond (c : LateOwnerClaim) := c.mayUseSecond && c.secondChosen
def refund (c : LateOwnerClaim) :=
  refundRequired c.onSecond (c.firstPaidByDecemberTen && c.secondPaidByDecemberTen)
    c.submittedToAuditor c.taxReductionCents c.secondDueCents
def partialRows (c : LateOwnerClaim) (applies : Bool) (valueCents : Nat) : List EstimateLine :=
  [installmentLine (applies && c.late) valueCents,
   taxLine (applies && c.mayUseSecond) "May apply to the second installment." ++
     taxLine (applies && c.onSecond && !c.firstPaidByDecemberTen) "First installment becomes delinquent with penalty.",
   taxLine (applies && c.refund) "Refund due upon the claim to the auditor."]
def rows (c : LateOwnerClaim) :=
  c.partialRows c.dates.homeowner (California.Property.exemptCents .homeownerLate c.fullValueCents)
def ordinaryVeteranRows (c : LateOwnerClaim) :=
  c.partialRows (!c.dates.homeowner && c.dates.lien.year≥1976) (min 320000 (California.ppm c.fullValueCents 800000))
end LateOwnerClaim

def occupiedTitle : HomeTitle := ⟨true,true,false,true,false,true,.principal,false⟩
def winterFiling (day : Nat) : PositionOnRoll :=
  ⟨⟨2025,1,1⟩,⟨2024,12,1⟩,⟨2025,2,18⟩,⟨2025,12,day⟩,true,true,none,true,none⟩
def lateSignature : Defect := ⟨true,true,false,true,⟨2025,8,31⟩,⟨2025,2,18⟩⟩
def lateOnRoll (day : Nat) : LateOwnerClaim :=
  ⟨{winterFiling day with newOrPreviouslyExemptVeteranTimelyRejected:=false},⟨2025,12,10⟩,
    true,800000,true,true,true,5600,70000,true⟩
theorem december_refund_boundary :
    (lateOnRoll 10).refund=true ∧ (lateOnRoll 11).refund=false ∧
    (winterFiling 10).homeAlternative=some ⟨2026,1,1⟩ := by decide

end TaxLaw.IncomeDeductionsLaw
