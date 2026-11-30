import TaxLaw.DisclosureAgreements
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

def priorWaiverCut (p : DisclosureAccount) := Remedy.back (vdSigning p) 72
def oldAssessmentWaived (p : DisclosureAccount) :=
  let q := p.profile
  bindingDisclosure p && withinProgram q.queriedYearStart (vdSigning p) q.queriedYearEnd &&
    q.queriedYearEnd.stamp < (priorWaiverCut p).stamp
def mayWaiveSpecified (p : DisclosureAccount) :=
  bindingDisclosure p && vdYearsValid p && recentWaivableSource p.profile &&
    p.priorSixYears.any (fun y => y.yearEnd == p.profile.queriedYearEnd)
def discretionaryRelief (p : DisclosureAccount) (k : WaiverCategory) :=
  mayWaiveSpecified p && k != .other && p.boardWaivedForQueriedItem.contains k
def noPriorEstimatedCharge (p : DisclosureAccount) :=
  bindingDisclosure p && p.estimatedInstallmentDue.any (fun d => d.valid && d.stamp < (vdSigning p).stamp)
def assessingDisclosureOffer (p : DisclosureAccount) :=
  let qualified := eligibleApplicant p.profile
  let q := p.decision
  let endReview := decisionBy q
  let row := directRow
  [row qualified "FTB and the qualified applicant may enter a binding agreement." ++
     row (bindingDisclosure p) "Approved and binding under the modeled requirements.",
   row true "Mandatory FTB administrative duties.",
   row true "Provide guidelines and application procedures.",
   row true "Accept anonymous applications.",
   row true "Accept applications through the Multistate Tax Commission National Nexus Program.",
   row qualified "Consider each statutory criterion.",
   row qualified "Prior state activity, magnitude and circumstances of nexus.",
   row qualified "Reasonably prudent business view of immunity under Public Law 86-272 or otherwise.",
   row qualified "Reasonable reliance on fiduciary or competent advice of immunity.",
   row qualified "Absence of evidence of willful disregard or neglect.",
   row qualified "Demonstrations of good faith.",
   row qualified "Benefits to the state.",
   row q.received.valid "Act on the application by this date." ++
     [clause q.received.valid False (.deadline (plusDays 120 q.received))],
   row qualified "Use the criteria in entering an agreement.",
   row (boardApprovedVDA q) "Board itself approved the agreement expressly or by lapse of time.",
   row true "Executive Officer and Chief Counsel must recommend and submit.",
   row true "Maintain anonymity in recommendation.",
   [clause endReview.isSome False (.deadline (endReview.getD q.received))],
   row (deemedApproved q) "Deemed approved after 45 days without a valid decision.",
   row (timelyBoardVote q == some false) "Timely disapproval by majority vote.",
   row true "Board members may participate only as provided by subdivision (c)."]
def assessmentWaiverRows (p : DisclosureAccount) :=
  let active := bindingDisclosure p
  let able := mayWaiveSpecified p
  let old := oldAssessmentWaived p
  let waiver := fun k msg =>
    directRow able msg ++ directRow (discretionaryRelief p k) "FTB agreed to waive this category for the queried item."
  [directRow active "Include the applicable statutory terms.",
   directRow active "Subject to the applicant-specific limits of section 19192.",
   directRow old "Waive authority to assess or propose taxes, additions, fees and penalties for years ending strictly before this cutoff." ++
     [clause active False (.deadline (priorWaiverCut p))],
   directRow (old && p.profile.activity.kind == .trust) "Preserve section 17745 taxation of trust income to a beneficiary.",
   directRow able "Discretionary relief within the six immediately preceding tax years.",
   waiver .failure19131 "Section 19131 nonfiling.",waiver .payment19132 "Section 19132 nonpayment.",
   waiver .estimate19136 "Section 19136 estimated tax.",
   waiver .code6810or8810a "Section 19141 only for Corporations Code section 6810 or 8810(a).",
   waiver .foreign19141_5 "Section 19141.5 information or records.",
   waiver .corporationEstimate19142 "Section 19142 corporate underpayment.",
   waiver .partnership19172 "Section 19172 partnership returns under section 18633 or 18633.5.",
   waiver .subchapterS19172_5 "Section 19172.5 S corporation return under section 18601.",
   waiver .informationReturns19183 "Section 19183 failure to file information returns.",
   waiver .contract23305_1 "Section 23305.1 contract voidability relief."]
def agreementDutyRows (p : DisclosureAccount) :=
  let x := p.profile
  let active := bindingDisclosure p
  let valid := active && vdYearsValid p
  let row := directRow
  [row active "Applicant's performance duties.",
   row active "Each of the six immediately preceding taxable years." ++
     [clause (active && !vdYearsValid p) False (.review "Check the designated six taxable years and return dates.")],
   row active "Fully and voluntarily disclose material liability facts on the entity's application.",
   [clause valid False (Effect.deadline (disclosureDue p))],
   row active "File all required returns.",
   row active "Pay tax, interest, fees and penalties in full as prescribed, excluding specifically waived penalties." ++
     row (active && x.role == .entity) "Section 23153(f)(1) inapplicable to the admitted entity.",
   row active "Agree to file all returns and pay all amounts due prospectively.",
   row valid "FTB may extend to the later of this 120-day date and the latest extended relief-year return deadline." ++
     [clause valid False (.deadline (vdExtendedBy p))],
   row (noPriorEstimatedCharge p) "No section 19136 or 19142 addition attributable to this pre-signing installment.",
   row (x.queriedYearStart.valid && x.queriedYearStart.year ≥ 1997) "1996 amendments within date range.",
   transitionAtSigning x 2002,transitionAtSigning x 2005,transitionAtSigning x 2011,
   transitionAtSigning x 2018 ++ [clause (!modernAgreement x) False (.review "Check earlier agreement law.")]]
def disclosureAuthorityRows (src : String) (p : DisclosureAccount) : Plan Effect :=
  ⟨src,assessingDisclosureOffer p ++ assessmentWaiverRows p ++ agreementDutyRows p⟩
theorem date_extension_and_waiver_limits :
    let q := warehouseDisclosure
    disclosureDue q = ⟨2026,5,28⟩ ∧ vdExtendedBy q = ⟨2026,10,15⟩ ∧
    discretionaryRelief q .informationReturns19183 ∧
    !discretionaryRelief {q with profile := warehouseMember} .informationReturns19183 ∧
    noPriorEstimatedCharge {q with profile := warehouseMember} ∧
    !noPriorEstimatedCharge {q with estimatedInstallmentDue := some ⟨2026,4,28⟩} ∧
    !discretionaryRelief defectiveVDA .informationReturns19183 := by decide +kernel
end TaxLaw.StateProcedureLaw
