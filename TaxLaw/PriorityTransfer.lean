import TaxLaw.PriorityRetail
import TaxLaw.ListedProperty
namespace TaxLaw.Priority
open Lean
open Quoted

open Realty
open California (Date)

def eligibleParcel (t : Date) (c : Claim) :=
  c.certifiedNoCompetingBaseTransfer && family c.parties && used t c.premises
def byTransfer (t : Date) (c : Claim) := ISO.within t 36 c.claimDate && beforeEnd c c.claimDate
def byMail (c : Claim) := c.mailedSupplementalOrEscape.any (fun n => ISO.within n 6 c.claimDate)

theorem late_exclusion (t : Date) (c : Claim) (qualified : eligibleParcel t c)
    (held : beforeEnd c (lastFiling c)) (missed : ¬timely t c) :
    interpret lateClaim (some true) (given lateClaimAt .exceptionAltersCurrentRule true) =
      found .useReferencedException ∧
    award t c = .prospective (prospectiveYear t c) ∧ c.claimDate.year ≤ prospectiveYear t c := by
  refine ⟨choose lateClaimAt .exceptFor true "paragraph (3)" true (by decide),?_,?_⟩
  · unfold eligibleParcel at qualified
    simp [award,qualified,held,missed]
  · unfold prospectiveYear; simp [missed]; split <;> omega

theorem notice_displaces (t : Date) (c : Claim) (_ordinaryExpired : ¬byTransfer t c)
    (notice : byMail c) :
    interpret ordinaryClaim (some true) (given ordinaryClaimAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧ timely t c ∧
    (award t c = .retroactive ↔ eligibleParcel t c ∧ timelyResidence t c) := by
  have i : timely t c := by unfold byMail at notice; simp [timely,notice]
  refine ⟨choose ordinaryClaimAt .despite true "subparagraph (A)" true (by decide),i,?_⟩
  simp [retroactive_iff,eligibleParcel,i,and_assoc]

theorem fire_priority (t : Date) (c : Claim) (expired : ¬byTransfer t c) (expiredMail : ¬byMail c)
    (conditions : c.wildfire.any (fireConditions t))
    (mailed : c.mailedSupplementalOrEscape.any (fun n => ISO.within n 36 c.claimDate)) :
    let allowed := decide (c.claimDate.stamp < 20310101)
    interpret filingCutoff (some true) (given filingCutoffAt .constraintAllowsCurrentRule allowed) =
      found (.allowUnderStatedConstraint allowed) ∧
    (allowed → interpret noticeLimit (some true) (given noticeLimitAt .conflictOnPoint true) =
      found .currentControlsOnConflict) ∧
    (timely t c = allowed) ∧
    (award t c = .retroactive ↔ eligibleParcel t c ∧ timelyResidence t c ∧ allowed) := by
  have q : timely t c = decide (c.claimDate.stamp < 20310101) := by
    change (byTransfer t c || byMail c || extension t c 36 c.claimDate) = _
    simp [expired,expiredMail,extension,conditions,mailed]
  refine ⟨choose filingCutoffAt .subject false "subparagraph (C) of this paragraph" _ (by decide),
    fun _ => choose noticeLimitAt .despite true "subparagraph (B) of paragraph (1)" true (by decide),q,?_⟩
  simp [retroactive_iff,eligibleParcel,q]; grind

theorem filing_not_occupancy (t : Date) (c : Claim)
    (home : c.premises = .home true moved filed) (_late : ¬ISO.within t 12 filed)
    (extended : extension t c 12 filed) :
    interpret occupiedHome (some true) (given occupiedHomeAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧
    timelyResidence t c ∧ (¬ISO.within t 12 moved → award t c = .unavailable) := by
  refine ⟨choose occupiedHomeAt .despite false "subparagraph (B) of paragraph (1) of subdivision (a)" true (by decide),?_,?_⟩
  · simp [timelyResidence,home,extended]
  · intro h; simp [award,used,home,h]
end TaxLaw.Priority
