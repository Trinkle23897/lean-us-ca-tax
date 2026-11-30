import TaxLaw.DeferredPlanOfPublicEmployer

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts

def exemptVolunteerAmount : PublicCompensation → Bool
  | .volunteer qualified reasonable annual => qualified && reasonable && annual ≤ 7500
  | _ => false

def schoolProtected (q : PublicDeferralRecord) :=
  let n := q.presentValueDeferredNetOfPriorInclusion
  match q.compensation with
  | .schoolEarly _ true cap => min cap n
  | .schoolRetention _ true _ => min 47000 n
  | _ => 0

def publicExemptionsRows (q : PublicDeferralRecord) : List Finding :=
  let p := q.participant
  let d := q.payment
  let k := q.compensation
  let gov := p.governmental
  let other := p.exemptEligibleNonchurch
  let ok := (publicDeferralIncome q).isSome
  let small := qualifiesSmallPayment d
  let elect := !gov && d.timelySingleFurtherElection
  let volunteer := match k with | .volunteer .. => true | _ => false
  let eligibleVolunteer := exemptVolunteerAmount k
  let early := match k with | .schoolEarly _ yes _ => yes | _ => false
  let agency := match k with | .schoolEarly assn _ _ => !assn | _ => false
  let learn := instructionIf early
  let defs := instructionIf true
  let matchRoth := gov && ageMore p > 0
  let db := gov && ok && d.directToPublicDBServicePurchaseOrRepayment > 0
  let roll := ok && gov && d.governmentalDirectOrQualifyingRollover > 0
  let notify := instructionIf roll
  [defs "Apply service and employer definitions.",
   instructionIf ((gov || other) && k != .church) "Covered employer.",
   instructionIf gov "Governmental agency, unit or instrumentality.",
   instructionIf other "Tax-exempt nongovernmental organization.",
   defs "Independent contractor service included subject to nonelective exception.",
   defs "Participant eligible to defer.",
   defs "Beneficiary includes estate and other recipient under plan.",
   amountIf true p.includibleCompensation ++ defs "Apply §415(c)(3).",
   amountIf true q.presentValueDeferredNetOfPriorInclusion,
   defs "Disregard community property law when computing includible compensation.",
   defs "Include gains from property dispositions as attributable income.",
   instructionIf other "Apply special availability rules.",
   instructionIf (other && small) "Small distribution right alone does not cause availability.",
   amountIf small d.totalNonrolloverBalance,
   instructionIf small "Distribution conditions met.",
   countIf small d.monthsSinceLastDeferral,
   instructionIf small "No earlier small distribution.",
   instructionIf small "Permitted under subsection (d).",
   instructionIf elect "Further election right alone does not establish availability.",
   instructionIf elect "Elect after earliest lawful availability and before commencement.",
   countIf elect 1,
   amountIf ok d.amountTransferredToOtherEligible457,
   instructionIf (k == .leaveOrSeverance || eligibleVolunteer) "Outside deferred compensation.",
   instructionIf (k == .leaveOrSeverance) "Bona fide vacation, sickness, comp time, severance, disability or death benefits.",
   instructionIf eligibleVolunteer "Length-of-service-only program for qualifying volunteers and beneficiaries.",
   instructionIf eligibleVolunteer "Compensation is limited to permitted forms.",
   instructionIf volunteer "Permit reasonable expense allowance or reimbursement.",
   instructionIf volunteer "Permit nominal fees and reasonable benefits.",
   amountIf volunteer 6000,
   amountIf volunteer 7500,
   instructionIf volunteer "For defined benefits value the most valuable payment using reasonable assumptions at later of current or earliest unreduced age.",
   instructionIf volunteer "Firefighting, prevention, emergency medical or ambulance services only.",
   learn "Voluntary early retirement.",
   learn "Early retirement, subsidy or qualifying §411(a)(9) supplement.",
   learn "Coordinate with exempt §401(a) defined benefit plan.",
   amountIf early (schoolProtected q) ++ learn "Bona fide severance only within benefits otherwise permitted assuming §411.",
   learn "Educational sponsor only.",
   instructionIf (early && agency) "Local educational agency.",
   instructionIf (early && !agency) "Exempt §501(c)(5) or (6) association principally representing local educational staff.",
   instructionIf (k == .nonelectiveNonemployee) "Nonemployee nonelective pay outside §457.",
   instructionIf (k == .nonelectiveNonemployee) "Uniform coverage for each relationship after initial service without options.",
   instructionIf (k == .church) "Church or qualified church-controlled employer outside.",
   instructionIf (k == .excess415m) "Exempt from ceilings and separate from other eligibility tests.",
   amountIf true 15000,
   amountIf true 23500,
   notify "Governmental plan rollover.",
   notify "Eligible §402(c)(4) distribution.",
   notify "Transfer to eligible §402(c)(8)(B) plan.",
   notify "Transfer distributed property itself where required.",
   amountIf roll d.governmentalDirectOrQualifyingRollover,
   notify "Apply specified §402(c) rules and §402(f) notice.",
   notify "Report as qualified-plan rollover.",
   amountIf db d.directToPublicDBServicePurchaseOrRepayment,
   instructionIf (db && d.purchaseRatherThanRepayment) "Permissive service credit purchase.",
   instructionIf (db && !d.purchaseRatherThanRepayment) "§415(k)(3) repayment.",
   amountIf matchRoth (publicCatchupLimit q) ++ instructionIf q.effective457e18TransitionReliefEstablished "Verify legal applicability of separate §457(e)(18) transition treatment.",
   amountIf matchRoth (min p.includibleCompensation (general457 p + min p.selectedRoth (ageMore p))),
   amountIf matchRoth (general457 p),
   amountIf matchRoth (min p.selectedRoth (ageMore p)),
   amountIf matchRoth (special457 p)]
end TaxLaw.CorporateEarningsLaw
