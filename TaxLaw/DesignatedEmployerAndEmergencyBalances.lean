import TaxLaw.EmployeeElectionsAndAppreciation
import TaxLaw.OpeningRothAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw

structure LinkedSavings where
  participantEligible : Bool
  becameHCE : Bool
  sponsorMaximum : Nat
  existingPrincipal : Nat
  totalBalance : Nat
  requested : Nat
  otherDesignated : Bool
  electedRedirect : Option Nat
  defaultBP : Option Nat
  noticeDaysBefore : Nat
  priorMatchThisYear : Nat
  standardMatchBP : Nat
  matchRoomAfterOrdinaryDeferrals : Nat
  contributionsThisYear : Nat
  excessToCorrect : Nat
  terminated : Bool
  requestedTransfer : Nat
  deriving Repr, ToJson, FromJson

def eligibleLinkedAccount (e : LinkedSavings) :=
  e.participantEligible && !e.becameHCE && !e.terminated && e.defaultBP.all (· ≤ 300)

structure SavingsBalanceChange where
  accepted : Nat
  redirected : Nat
  rejected : Nat
  matchUnits : Nat
  transferOut : Nat
  deriving Repr, ToJson, DecidableEq

def allocateEmergencySavings (e : LinkedSavings) : SavingsBalanceChange :=
  let limit := min 2500 e.sponsorMaximum
  let accepted := if eligibleLinkedAccount e then min e.requested (limit-e.existingPrincipal) else 0
  let remaining := e.requested-accepted
  let redirected := if eligibleLinkedAccount e && e.otherDesignated then
    min remaining (e.electedRedirect.getD remaining) else 0
  let room := min e.matchRoomAfterOrdinaryDeferrals (limit-e.priorMatchThisYear)
  let transfer := if e.terminated && e.otherDesignated then min e.totalBalance e.requestedTransfer else 0
  ⟨accepted,redirected,remaining-redirected,min (accepted*e.standardMatchBP) (room*10000),transfer⟩

def nearSavingsLimit (becameHCE : Bool) : LinkedSavings :=
  ⟨true,becameHCE,3000,2250,2720,600,true,none,some 300,60,2400,5000,900,1400,0,false,0⟩

theorem emergency_limit_omits_earnings_but_caps_annual_match :
    allocateEmergencySavings (nearSavingsLimit false) = ⟨250,350,0,1000000,0⟩ ∧
    allocateEmergencySavings (nearSavingsLimit true) = ⟨0,0,600,0,0⟩ ∧
    (allocateEmergencySavings {nearSavingsLimit true with terminated := true, requestedTransfer := 2720}).transferOut
     = 2720 := by decide +kernel

def linkedAccountRows (e : LinkedSavings) : List Finding :=
  let rule := instructionIf true
  let eligible := eligibleLinkedAccount e
  let s := allocateEmergencySavings e
  [rule "Use an applicable defined contribution plan.",
   rule "Allow optional emergency savings features.",
   rule "Maintain a pension-linked account under ERISA 801.",
   rule "Select enrollment method.",
   rule "Offer voluntary enrollment.",
   rule "Alternatively enroll automatically under statutory limits.",
   rule "Apply mandatory safeguards.",
   rule "Separate contributions and allocable earnings.",
   rule "Maintain separate records.",
   rule "Permit emergency-account withdrawals.",
   instructionIf eligible "This participant can contribute.",
   rule "Require plan age, service and other conditions.",
   rule "Exclude highly compensated employees under 414(q).",
   amountIf e.becameHCE e.totalBalance ++ instructionIf e.becameHCE "Keep withdrawal rights but stop further contributions.",
   amountIf true s.accepted,
   amountIf true 2500,
   amountIf true e.sponsorMaximum,
   rule "Index after 2024 under 415(d) from the July 2023 quarter rounding increases down to $100.",
   amountIf eligible (e.requested-s.accepted),
   amountIf eligible s.redirected,
   rule "Deliver elected increases to the other designated account.",
   rule "In absence of election continue the same rate in the other account.",
   amountIf true s.rejected,
   rule "Define automatic enrollment.",
   ratioIf (e.defaultBP.isSome && eligible) (e.defaultBP.getD 0) 10000,
   rule "Allow affirmative changes on reasonable notice.",
   rule "Allow opting out.",
   rule "Require sponsor selection.",
   rule "Set automatic contributions at most three percent.",
   rule "Amend in advance for the new year at most once annually.",
   instructionIf (e.noticeDaysBefore < 30 || e.noticeDaysBefore > 90) "Notice must precede first contribution or rate adjustment by 30 to 90 days and recur annually.",
   rule "Describe short-term emergency purpose.",
   rule "Describe tax and contribution limits.",
   rule "Disclose fees and restrictions.",
   rule "Explain elections, changes, opting out and withdrawals.",
   rule "State intended rate or change.",
   rule "State balance and amount or percentage contributed.",
   rule "Identify the designated investment option.",
   rule "Describe account elections on termination.",
   rule "Explain withdrawal and contribution rules on becoming highly compensated.",
   rule "Require accessible notices.",
   rule "Explain rights and obligations accurately and comprehensively.",
   rule "Write for the average participant.",
   rule "Permit combined notices.",
   shareIf eligible s.matchUnits 10000 ++ instructionIf eligible "Apply the ordinary match rate up to the account ceiling for this plan year. Credit the ordinary retirement account.",
   amountIf eligible e.matchRoomAfterOrdinaryDeferrals,
   rule "Apply the section 401(m)(4)(A) match definition.",
   amountIf true e.totalBalance ++ instructionIf true "Allow whole or partial withdrawal at least monthly. Distribute promptly.",
   rule "Treat authorized withdrawals under these special rules.",
   rule "Treat the distribution as qualified.",
   rule "Satisfy the 401(k), 403(b) and 457 withdrawal restrictions.",
   instructionIf e.terminated "Allow elections when employment or account ends.",
   amountIf e.terminated s.transferOut,
   amountIf e.terminated (e.totalBalance-s.transferOut) ++ instructionIf e.terminated "Make remaining funds reasonably promptly available.",
   rule "Bar transfers in from any other employer-plan account.",
   rule "Waive section 408A(d)(3)(F) recapture.",
   amountIf true (min e.excessToCorrect e.contributionsThisYear) ++ instructionIf true "Correct elective excess here first up to this year's contributions.",
   rule "Omit direct rollover, notice and withholding eligibility.",
   instructionIf (s.transferOut > 0) "Recognize the termination transfer as an eligible rollover except under 401(a)(31)(B).",
   rule "Allow terminating this feature notwithstanding 411(d)(6).",
   rule "Apply limited matching safeguards.",
   rule "Permit reasonable match restrictions only to prevent excess amount or frequency manipulation.",
   rule "Allow continued matching after withdrawal.",
   rule "Require Treasury and Labor guidance within twelve months after SECURE 2.0."]

structure DesignatedPlanYear where
  kind : ReceivingPlan
  separateRecordsAndElections : Bool
  otherwiseExcludable : Nat
  nondesignated : Nat
  requested : Nat
  designatedMatching : Nat
  designatedNonelective : Nat
  allEmployerDesignationsVested : Bool
  inPlanTaxableRollover : Nat
  otherwiseLocked : Bool
  withdrawal : Retirement.RothFacts
  uncorrectedExcess : Nat
  latePrincipalDistributed : Nat
  grossOrdinaryDraw : Nat
  balanceBeforeDraw : Nat
  netBasisWithoutLateExcess : Nat
  correctiveIncome : Nat
  emergency : Option LinkedSavings
  deriving Repr, ToJson, FromJson

def qualifiedDesignated (x : DesignatedPlanYear) :=
  [ReceivingPlan.trust,.shelteredContract,.government].contains x.kind &&
  x.separateRecordsAndElections && x.allEmployerDesignationsVested

def designatedIncome (x : DesignatedPlanYear) : Option Nat := do
  guard (qualifiedDesignated x && x.latePrincipalDistributed ≤ x.uncorrectedExcess &&
    x.grossOrdinaryDraw ≤ x.balanceBeforeDraw)
  let full ← rothWindow true x.withdrawal
  let corrections := x.correctiveIncome + x.latePrincipalDistributed
  if full || x.grossOrdinaryDraw == 0 then return corrections
  let free ← Pension.ratioExclusion x.grossOrdinaryDraw x.netBasisWithoutLateExcess
    x.balanceBeforeDraw x.netBasisWithoutLateExcess
  return corrections+x.grossOrdinaryDraw-free

def designatedRothRows (x : DesignatedPlanYear) : List Finding :=
  let rule := instructionIf true
  let valid := qualifiedDesignated x
  let room := x.otherwiseExcludable-x.nondesignated
  let designated := min x.requested room
  let f := x.withdrawal
  let qualified := valid && (rothWindow true f).getD false
  let late := x.uncorrectedExcess > 0
  let convert := valid && x.inPlanTaxableRollover > 0
  List.flatten [
  [instructionIf valid "Accept an employee's program designation.",
   amountIf valid designated ++ instructionIf valid "Include designated deferrals while preserving elective status.",
   amountIf valid x.designatedMatching ++ instructionIf valid "Tax designated employer matches including matches for qualified loan payments under 401(m)(13).",
   amountIf valid x.designatedNonelective ++ instructionIf valid "Vest and include designated nonelective contributions.",
   rule "Preserve plan qualification on offering a Roth program.",
   rule "Define qualifying programs.",
   rule "Permit employee designation replacing some or all ordinary elective, matching or nonelective amounts.",
   rule "Require account segregation.",
   rule "Establish separate accounts for contributions and allocable earnings.",
   rule "Keep distinct records by account.",
   rule "Apply the contribution definition.",
   rule "Permit all three designated contribution classes.",
   rule "Use contributions otherwise excluded.",
   rule "Obtain timely election against exclusion.",
   amountIf valid room,
   amountIf valid x.otherwiseExcludable,
   amountIf valid x.nondesignated,
   rule "Restrict transfers from designated Roth.",
   rule "Allow another designated account of the individual.",
   rule "Allow the individual's Roth IRA.",
   rule "Ignore rollovers when testing designation limits.",
   instructionIf convert "Tax non-Roth in-plan rollovers.",
   amountIf convert x.inPlanTaxableRollover,
   amountIf convert 0 ++ instructionIf convert "Waive 72(t) on conversion.",
   rule "Use 2011 and 2012 for the 2010 taxable spread unless electing current inclusion.",
   rule "Freeze the election at the return deadline.",
   instructionIf convert "Receive a qualified transfer of non-Roth funds into designated Roth under the same plan.",
   instructionIf convert "Omit conversions from designated contribution tests.",
   instructionIf convert "Apply 408A reporting, transition acceleration and five-year recapture.",
   instructionIf x.otherwiseLocked "Permit an in-plan election on locked funds.",
   instructionIf x.otherwiseLocked "Allow direct transfer of otherwise unavailable funds.",
   amountIf x.otherwiseLocked x.inPlanTaxableRollover,
   instructionIf x.otherwiseLocked "Preserve the specified withdrawal restrictions in 401(k), 403(b) and 457(d).",
   rule "Characterize the distribution separately.",
   amountIf qualified 0,
   rule "Use the designated-account qualification rules.",
   rule "Require age 59½, death or disability. Omit the first-home ground.",
   countIf true (Retirement.rothStart f+5),
   countIf true f.firstContributionTaxYear,
   countIf f.transferFromEarlierDesignatedTaxYear.isSome (Retirement.rothStart f),
   instructionIf f.correctedExcess "Exclude corrective amounts and earnings under 402(g) or 401(k)(8) from qualification.",
   instructionIf late "Excess Roth deferrals were retained after the first April 15 following the deferral year.",
   amountIf late x.uncorrectedExcess ++ instructionIf late "Deny investment treatment for these excess deferrals.",
   amountIf late x.latePrincipalDistributed ++ instructionIf late "Tax those amounts when distributed.",
   optionalAmount (designatedIncome x) ++ instructionIf true "Apply section 72 separately to the designated account.",
   rule "Displace lifetime mandatory payment requirements.",
   rule "Disregard section 401(a)(9)(A).",
   rule "Disregard incidental death benefit requirements."],
  whenPlanApplies (valid && x.emergency.isSome) (linkedAccountRows (x.emergency.getD (nearSavingsLimit false))),
  [rule "Define applicable accounts and contributions.",
   instructionIf valid "Use eligible employer plans only.",
   instructionIf (x.kind == .trust) "Include exempt section 401(a) trusts.",
   instructionIf (x.kind == .shelteredContract) "Include employer 403(b) annuity plans.",
   instructionIf (x.kind == .government) "Include eligible governmental 457(b) plans.",
   rule "Identify deferrals.",
   rule "Include elective section 402(g)(3)(A) and (C) deferrals.",
   rule "Include elected governmental 457 deferrals.",
   rule "Identify matches.",
   rule "Include section 401(m)(4)(A) matches.",
   rule "Include government plan matching of elective deferrals or qualified student payments.",
   rule "Require vesting on receipt."]]

def designatedFirstHouse (plan : Bool) : DesignatedPlanYear :=
  ⟨.trust,true,23500,14000,9400,2100,0,true,0,false,homeRoth plan,0,0,8000,
    20000,15000,0,some (nearSavingsLimit false)⟩

theorem employer_roth_home_payment_still_recovers_prorated_cost :
    rothWindow false (homeRoth false) = some true ∧
    designatedIncome (designatedFirstHouse true) = some 2000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
