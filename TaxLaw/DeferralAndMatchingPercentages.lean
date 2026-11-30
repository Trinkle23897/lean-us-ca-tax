import TaxLaw.ParticipationAndCoverage
import TaxLaw.EmployeeProtectionInTrust

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

/-- Count only eligible participants after aggregation and statutory exclusions.
    Include noncontributors. For ACP first remove excess deferrals and ADP corrections. -/
structure PlanContributor where
  compensationCents : Nat
  countedCents : Nat
  deriving Repr, ToJson, FromJson

def roundedPlanRatio (n d : Nat) := (2*n+d)/(2*d)

def contributionBP (e : PlanContributor) :=
  roundedPlanRatio (e.countedCents*10000) e.compensationCents

def averageContributorBP (group : List PlanContributor) :=
  roundedPlanRatio (group.map contributionBP).sum group.length

def totalCounted (group : List PlanContributor) := (group.map (·.countedCents)).sum

structure TestingPercentage where
  high : List PlanContributor := []
  other : List PlanContributor := []
  currentYear : Bool := false
  firstNotSuccessor : Bool := false
  allowedAfterPercentageLeveling : Option Nat := none
  incomeThroughYearEndCents : Int := 0
  actualCorrectionByNextClose : Bool := false
  assignedByStatutoryDollarOrdering : Bool := false
  paidWithIncome : Nat := 0
  authorizedRecharacterization : Nat := 0
  employerForfeitureWithEarnings : Nat := 0
  employeeCorrectionPrincipal : Nat := 0
  deriving Repr, ToJson, FromJson

def comparisonBP (q : TestingPercentage) :=
  if q.firstNotSuccessor && !q.currentYear then 300 else averageContributorBP q.other

def validPercentRoster (q : TestingPercentage) :=
  (q.high ++ q.other).all (fun p => p.countedCents == 0 || p.compensationCents > 0)

def maximumTestBP (n : Nat) := max (5*n/4) (min (n+200) (2*n))

def passesPercentage (q : TestingPercentage) :=
  validPercentRoster q && ((q.other.isEmpty && (!q.firstNotSuccessor || q.currentYear)) ||
    averageContributorBP q.high ≤ maximumTestBP (comparisonBP q))

def excessTestCents (q : TestingPercentage) : Option Nat := do
  guard (validPercentRoster q)
  if passesPercentage q then return 0
  let allowed ← q.allowedAfterPercentageLeveling
  guard (allowed ≤ totalCounted q.high)
  return totalCounted q.high - allowed

/-- Net income is attributable to the portion requiring actual distribution or forfeiture.
    Authorized recharacterizations already satisfy separate timing and eligibility rules. -/
def correctedPercentage (acp : Bool) (q : TestingPercentage) :=
  (excessTestCents q).any fun excess =>
    let flipped := if acp then 0 else q.authorizedRecharacterization
    let owed := (Int.ofNat (excess - flipped) + q.incomeThroughYearEndCents).toNat
    let paid := q.paidWithIncome + if acp then q.employerForfeitureWithEarnings else 0
    q.actualCorrectionByNextClose && q.assignedByStatutoryDollarOrdering &&
      flipped ≤ excess && owed ≤ paid

theorem maximum_percent_matches_both_statutory_tests (h low : Nat) :
    h ≤ maximumTestBP low ↔ 4*h ≤ 5*low ∨ (h ≤ low+200 ∧ h ≤ 2*low) := by
  unfold maximumTestBP
  omega

def unequalWageADP (cents : Nat) : TestingPercentage :=
  { high := [⟨20000000,cents⟩], other := [⟨3000000,0⟩,⟨13000000,780000⟩] }

theorem zero_deferrals_count_equally_despite_smaller_pay :
    comparisonBP (unequalWageADP 1000000) = 300 ∧
    passesPercentage (unequalWageADP 1000000) = true ∧
    passesPercentage (unequalWageADP 1002000) = false := by decide +kernel

structure CashElectionsPlan where
  includesCODA : Bool := true
  profitOrStock : Bool := true
  preERISAPension : Bool := false
  ruralCooperative : Bool := false
  stateLocal : Bool := false
  tribal : Bool := false
  grandfatheredSponsor : Bool := false
  improperLinkedBenefit : Bool := false
  coverage410 : Bool := false
  terminationWithoutSuccessorDC : Bool := false
  inLumpSum : Bool := false
  hours : ServiceHours := ⟨false,0,0,0,false⟩
  previouslyLTPT : Bool := false
  regularPathEarlierYear : Bool := false
  vestingPeriodsSince2021 : List Nat := []
  needCertifiedNoContraryKnowledge : Bool := false
  establishedHardship : Bool := false
  need : Nat := 0
  electiveBalance : Nat := 0
  qnec : Nat := 0
  qmac : Nat := 0
  earnings : Nat := 0
  adp : TestingPercentage := {}
  acp : TestingPercentage := {}
  deriving Repr, ToJson, FromJson

def mayUseCashElection (x : EmployeeFundTrust) (q : CashElectionsPlan) :=
  !x.db && (q.profitOrStock || q.ruralCooperative || q.preERISAPension) && !q.improperLinkedBenefit &&
    (!q.stateLocal || q.tribal || q.ruralCooperative || q.grandfatheredSponsor)

def onlyPartTimeTrack (q : CashElectionsPlan) :=
  !q.regularPathEarlierYear &&
    (q.previouslyLTPT || (canEnter q.hours && q.hours.yearsOfService == 0))

def hardshipLimit401 (q : CashElectionsPlan) :=
  if (q.profitOrStock || q.ruralCooperative) && (q.needCertifiedNoContraryKnowledge || q.establishedHardship) then
    min q.need (q.electiveBalance + q.qnec + q.qmac + q.earnings)
  else 0

def electiveDeferralRules (x : EmployeeFundTrust) (q : CashElectionsPlan) (substitute : Bool) : List Finding :=
  let t := q.adp
  let rule := instructionIf true
  let ordinary := canEnter q.hours
  let part := onlyPartTimeTrack q
  let terminating := q.terminationWithoutSuccessorDC && q.inLumpSum
  let hardship := hardshipLimit401 q > 0
  let low := comparisonBP t
  let excess := excessTestCents t
  let kindOK := mayUseCashElection x q
  let passes := x.government || (q.coverage410 && (passesPercentage t || correctedPercentage false t || substitute))
  [rule "Printed empty clause before cash and deferral rules.",
   instructionIf (kindOK && passes) "CODA alone preserves qualified status subject to remaining plan requirements.",
   instructionIf kindOK "Qualified cash arrangement requires eligible plan satisfying subsection (a).",
   rule "Employee elects contribution instead of current cash.",
   rule "Restrict amounts arising from these elections.",
   rule "Earliest payment requires permitted event.",
   rule "Separation, death or disability.",
   instructionIf terminating "Paragraph 10 termination.",
   rule "Profit-sharing or stock bonus from age 59½.",
   amountIf hardship (hardshipLimit401 q),
   rule "Qualified reservist during prescribed service window.",
   rule "Apply lifetime-income option removal timing.",
   rule "Allow §401(a)(39) payments.",
   rule "Completion of membership period or specified accumulation years alone insufficient.",
   rule "Lifetime transfer limited to direct move or qualified annuity contract.",
   rule "Require nonforfeitable elective rights.",
   instructionIf ordinary "Enter by earlier applicable service ceiling.",
   rule "Do not extend §410(a)(1) using its two-year rule.",
   instructionIf part "At least 500 hours in each of two consecutive twelve-month periods.",
   instructionIf (!passes) "Coverage or deferral test not established.",
   instructionIf q.coverage410 "Eligible employees meet §410(b)(1).",
   ratioIf true (averageContributorBP t.high) 10000,
   ratioIf true (125*low) 1000000,
   ratioIf true (min (low+200) (low*2)) 10000,
   rule "Combine arrangements treated together for coverage.",
   rule "Aggregate one HCE's employer arrangements. Elect current year comparison subject to change restrictions.",
   ratioIf true low 10000,
   centsIf true (totalCounted t.high),
   rule "Average individual ratios with respective compensation denominators.",
   instructionIf (passesPercentage t || substitute) "Satisfy (a)(4) for elective contributions.",
   rule "Count contributions paid to trust.",
   rule "Include elective employer payments.",
   rule "Employer may include authorized supplements.",
   rule "Qualified restricted vested matches.",
   rule "Qualified nonelective contributions.",
   instructionIf t.firstNotSuccessor "Apply first year rule.",
   ratioIf (t.firstNotSuccessor && !t.currentYear) 3 100,
   ratioIf t.currentYear (averageContributorBP t.other) 10000,
   rule "On §410(b)(4)(B) election permit exclusion of NHCEs below minimum age and service.",
   instructionIf x.government "Deem both tests met.",
   instructionIf q.improperLinkedBenefit "Contingent benefit defeats qualification except permitted match or small nonplan-funded incentive.",
   rule "Allow exempt sponsor subject to government exclusion.",
   instructionIf (q.stateLocal && !q.ruralCooperative && !q.tribal && !q.grandfatheredSponsor) "State and local plan barred.",
   instructionIf q.tribal "Include tribal subdivisions, agencies and wholly or partly owned chartered corporations.",
   rule "Except under (m), elective employer contribution remains employer contribution.",
   rule "Apply §414(q).",
   instructionIf q.preERISAPension "Pre-ERISA money purchase pension.",
   instructionIf q.preERISAPension "Defined contribution.",
   instructionIf q.preERISAPension "Salary reduction agreement in effect June 27, 1974.",
   instructionIf q.preERISAPension "Maintain ceiling under then-existing employer and employee formula.",
   instructionIf q.ruralCooperative "Apply rural cooperative exception.",
   instructionIf q.ruralCooperative "Pension plan.",
   instructionIf q.ruralCooperative "Defined contribution.",
   instructionIf q.ruralCooperative "Established and maintained by qualified cooperative.",
   instructionIf q.ruralCooperative "Permitted categories.",
   instructionIf q.ruralCooperative "Electric providers qualify under either test.",
   instructionIf q.ruralCooperative "Primarily mutual or cooperative electric service.",
   instructionIf q.ruralCooperative "Primarily public service through exempt entity or nonmunicipal governmental body.",
   instructionIf q.ruralCooperative "Include §501(c)(4),(6) entities with at least 80 percent qualifying electric members.",
   instructionIf q.ruralCooperative "Include §501(c)(12) telephone cooperatives.",
   instructionIf q.ruralCooperative "Include water organizations in either category.",
   instructionIf q.ruralCooperative "Mutual irrigation or ditch without 85 percent test.",
   instructionIf q.ruralCooperative "Municipal irrigation, conservation or drainage district.",
   instructionIf q.ruralCooperative "Include national association of permitted organizations.",
   instructionIf q.ruralCooperative "Permit hardship and age 59½ distributions.",
   instructionIf (correctedPercentage false t) "Proper correction by close of following plan year cures test.",
   centsIf t.actualCorrectionByNextClose t.paidWithIncome,
   centsIf t.actualCorrectionByNextClose t.authorizedRecharacterization,
   rule "Allow excess payments regardless of ordinary limits.",
   centsIf excess.isSome (excess.getD 0) ++ reviewIf excess.isNone "Supply regulator-approved maximum after percentage leveling, including catch-up exclusions.",
   centsIf true (totalCounted t.high),
   centsIf t.allowedAfterPercentageLeveling.isSome (t.allowedAfterPercentageLeveling.getD 0),
   rule "Allocate refund by dollar contributions after determining excess by highest percentages.",
   rule "No §72(t) additional tax on required distributions.",
   rule "Permit forfeiture of match on excess, excessive deferral, §414(w) withdrawal or aggregate correction.",
   rule "Apply §4979 separately.",
   rule "Use §414(s) compensation.",
   instructionIf q.terminationWithoutSuccessorDC "Termination with no other contribution plan except ESOP.",
   instructionIf terminating "Lump sum required.",
   rule "Apply §402(e)(4)(D) lump sum without triggering-event tests.",
   rule "Include annuity contract distributed by exempt qualified trust.",
   rule "Include contract distributed by §403(a) plan."]

def hardshipAndVestingRules (q : CashElectionsPlan) : List Finding :=
  let rule := instructionIf true
  let part := onlyPartTimeTrack q
  let hardship := hardshipLimit401 q > 0
  [instructionIf hardship "Hardship payment under §401(k)(2)(B).",
   amountIf hardship (hardshipLimit401 q),
   amountIf hardship q.electiveBalance,
   amountIf hardship q.qnec,
   amountIf hardship q.qmac,
   amountIf hardship q.earnings,
   rule "Do not require prior use of plan loan.",
   instructionIf q.needCertifiedNoContraryKnowledge "Administrator may rely on written certification subject to regulations.",
   rule "Immediate heavy need of deemed type.",
   amountIf q.needCertifiedNoContraryKnowledge q.need,
   rule "No reasonably available alternative.",
   rule "Apply 500-hour rule.",
   instructionIf q.hours.turned21ByApplicablePeriod "Meets minimum age at end of testing periods.",
   instructionIf part "Eligible solely under special route.",
   instructionIf part "No matching or nonelective contribution required solely by (a)(4).",
   instructionIf part "Optional exclusion from (a)(4), §410(b), ADP, ACP and specified safe harbors.",
   instructionIf part "May omit all such workers for §416(b),(c) vesting and benefits.",
   countIf (part || q.previouslyLTPT) ((q.vestingPeriodsSince2021.filter (· ≥ 500)).length),
   instructionIf (q.previouslyLTPT && q.regularPathEarlierYear) "End special exclusions after first year meeting normal standard. Preserve special vesting service.",
   instructionIf q.hours.exceptedFromPartTimeRule410b3 "Exempt §410(b)(3) employees.",
   rule "Use §410(a)(4) commencement deadline.",
   rule "Measure from employment under §410(a)(3)(A) period rules."]
end TaxLaw.CorporateEarningsLaw
