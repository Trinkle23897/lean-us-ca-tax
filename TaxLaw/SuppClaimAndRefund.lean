import TaxLaw.CompanyBusinessTests
import TaxLaw.QualificationThroughCoverage
import TaxLaw.SupplementalAppeals
import TaxLaw.SupplementalExemptionClocks

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)
open RealEstateLaw (ClaimRecord)

-- Use the law at the transfer. AB 1516 adds public schools only to the
-- same-use exception in subdivision (f), effective January 1, 2026.
def sameUseFilingWaiver (q : ClaimRecord) :=
  q.otherListedExemptPropertyAndSameUse && (q.category == .welfareOrEnumerated ||
    (q.category == .publicSchool && q.qualifyingEvent.year >= 2026))

def datedSupplementClaim (q : ClaimRecord) :=
  RealEstateLaw.actualClaim {q with otherListedExemptPropertyAndSameUse := sameUseFilingWaiver q}

def usableClaimDates (q : ClaimRecord) :=
  q.qualifyingEvent.valid && q.assessmentNotice.valid && q.firstInstallmentDelinquent.valid &&
    q.qualifyingEvent.stamp <= q.assessmentNotice.stamp &&
    q.assessmentNotice.stamp < q.firstInstallmentDelinquent.stamp &&
    q.allLocalQualificationsMet.all Date.valid && q.completeClaimOrAmendment.all Date.valid &&
    !(Supp.household q.category && q.federalOrganization.isSome)

def supplementalLateRelief (x : ClaimRecord × Bool) : List Finding :=
  let q := x.1
  let ok := usableClaimDates q
  let claim := datedSupplementClaim q
  let p := Supp.claim claim
  let additional := ok && p.eligible && p.amountAvailable > 0
  let timely := additional && p.filing == .current
  let before := additional && p.filing == .beforeDelinquency
  let afterDue := additional && p.filing == .afterwards
  let listed := q.category == .welfareOrEnumerated
  let other := !listed && !Supp.household q.category
  let required := ok && !Supp.carryClaim claim.applicant
  [centsIf (timely && q.alreadyExemptThisRoll == 0) p.addedCents ++ reviewIf (!ok) "Check dates and claimant class.",
   centsIf (timely && q.alreadyExemptThisRoll > 0) p.addedCents ++ instructionIf additional "Only unused exemption value applies to the increase.",
   dateIf required (plusDays 30 q.assessmentNotice) ++ instructionIf required "For full relief submit the board claim or amendment by this date.",
   instructionIf (listed && (before || afterDue)) "Cancel or refund per assessment for college, cemetery, church, religious, exhibition, veterans' organization, free public library, free museum or welfare exemption.",
   centsIf (listed && before) p.cancelOrRefundCents,
   centsIf (listed && afterDue) p.cancelOrRefundCents,
   instructionIf (listed && x.2) "Welfare and veterans' organizations follow section 254.5 with the supplemental filing dates.",
   centsIf (q.category == .household && before) p.addedCents ++ instructionIf (q.category == .household && before) "Cancel or refund tax attributable to this exempt value.",
   centsIf (q.category == .disabled && (before || afterDue)) p.addedCents ++ instructionIf (q.category == .disabled && (before || afterDue)) "Cancel or refund based on this exempt value.",
   instructionIf (other && (before || afterDue)) "Other exemptions qualify for cancellation or refund on late application.",
   centsIf (other && before) p.cancelOrRefundCents,
   centsIf (other && afterDue) p.cancelOrRefundCents,
   instructionIf ok "These supplemental filing deadlines supersede general late exemption rules.",
   countIf (ok && Supp.household q.category) (if q.qualifyingEvent.month ≤ 5 then 2 else 1) ++ instructionIf (ok && Supp.household q.category) "One household claim covers affected rolls. Carry a granted claim through continued title, principal occupancy at lien and statutory eligibility.",
   instructionIf (ok && q.constructionOnExemptRoll) "No additional claim until next lien date.",
   instructionIf (ok && sameUseFilingWaiver q) "Purchaser's existing listed exemption for the same use covers change in ownership.",
   instructionIf required "File for remaining changes under subdivision (c)."]

def beforeSchoolWaiver (x : ClaimRecord × Bool) :=
  whenPlanApplies (x.1.qualifyingEvent.year < 2026) (supplementalLateRelief x)

def nonprofitSuppClaim (q : ClaimRecord) : List Finding :=
  let valid := usableClaimDates q
  let p := (datedSupplementClaim q).applicant
  let charity := valid && p.qualifies501c3
  [dateIf charity (plusDays 180 q.qualifyingEvent) ++
   instructionIf (charity && Supp.eligible p) "Local qualifications met within extended period.",
   instructionIf charity "Organization qualifies under section 501(c)(3)." ++
   instructionIf (valid && !charity) "Ordinary section 75.22 period applies." ++
   reviewIf (!valid) "Check qualification and notice dates and claimant category."]

def tellAssessee (x : Date × Bool × Supp.Notices) : List Finding :=
  let n := x.2.2
  let ok := x.1.valid2025 && x.1.stamp <= n.assessmentNotice.printed.stamp &&
    (Supp.calendar n).toOption.isSome
  let rule := instructionIf ok
  let a := Supp.appeals n
  [rule "Notify on determining new base." ++ reviewIf (!ok) "Check event, assessment and 2025 bill calendar.",
   rule "State new base year value.",
   rule "State current roll value." ++ instructionIf (ok && x.1.month ≤ 5) "Include value on roll being prepared.",
   dateIf ok x.1,
   rule "State supplemental assessment amounts.",
   rule "Report exemptions on both affected rolls.",
   dateIf ok n.assessmentNotice.printed,
   rule "Identify constitutional Article XIII A authority.",
   rule "Include additional board-prescribed items.",
   dateIf ok (plusDays 30 n.assessmentNotice.printed) ++ rule "Give exemption filing instructions.",
   rule "Explain informal review and appeal outside ordinary equalization period." ++ dateIf (ok && !n.county1605cOrLA) a.1,
   dateIf (ok && n.county1605cOrLA) a.1 ++ instructionIf (ok && n.county1605cOrLA) "Appeal from later of bill mailing and postmark.",
   optionalDate (if ok then a.2.1 else none) ++ instructionIf (ok && a.2.1.isSome) "File sworn late receipt affidavit with application.",
   optionalDate (if ok then a.2.2 else none) ++ instructionIf (ok && a.2.2.isSome) "Written agreement on judgment error and stipulated full cash and assessed values.",
   rule "Give both ordinary-roll remedies.",
   rule "State sections 80 and 1603 requirements, procedure and deadlines.",
   rule "Explain section 51 criteria and section 1602 review.",
   rule "Explain paid-tax refund on affected rolls for negative supplemental assessment.",
   rule "Send regular US mail to latest known address." ++ instructionIf (ok && x.2.1) "Assessor may accept written request for email instead.",
   rule "Use board-approved form."]

def supplementalRefund (x : Supp.Overpaid) : List Finding :=
  let ok := x.negativeEnrolled.valid && x.sent.valid && x.negativeEnrolled.stamp <= x.sent.stamp
  let p := Supp.repay x
  let owed := ok && p.2.1 > 0
  [dateIf owed p.1 ++ instructionIf owed "Pay from supplemental receipts." ++
     reviewIf (!ok) "Check enrollment and mailing.",
   centsIf owed p.2.2 ++ dateIf (owed && p.2.2 > 0) (plusDays 30 x.negativeEnrolled) ++
     dateIf (owed && p.2.2 > 0) x.sent,
   centsIf ok p.2.1]

def schoolSameUsePurchase (year : Nat) : ClaimRecord :=
  ⟨⟨year,2,1⟩,some ⟨year,2,12⟩,none,.publicSchool,⟨year,6,2⟩,⟨year,12,10⟩,none,
   false,false,false,true,500000,0,460000,480000⟩

theorem school_same_use_change_2026 :
    (Supp.claim (datedSupplementClaim (schoolSameUsePurchase 2025))).addedCents = 0 ∧
    (Supp.claim (datedSupplementClaim (schoolSameUsePurchase 2026))).addedCents = 46000000 := by
  decide +kernel

def negSuppBill (days accrued : Nat) : Supp.Overpaid :=
  ⟨⟨2025,4,1⟩,plusDays days ⟨2025,4,1⟩,(250000,600000,440000),true,accrued⟩

theorem negative_roll_requires_both_thresholds :
    (Supp.repay (negSuppBill 90 1000)).2 = (160000,0) ∧
    (Supp.repay (negSuppBill 91 999)).2 = (160000,0) ∧
    (Supp.repay (negSuppBill 91 1000)).2 = (160000,1000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
