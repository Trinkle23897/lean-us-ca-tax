import TaxLaw.InterventionsInUnionPlans

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California EmployeePlan

def pensionDanger (s : Option Condition) :=
  s == some .serious || s == some .endangered

def planStatusRows (q : UnionRecovery) : List Finding :=
  let p := q.contribution.outlook
  let st := unionStatus2025 q
  let impaired := pensionDanger st
  let severe := st.any rehab
  let declining := st == some .declining
  let d := p.firstDeficiencyIgnoringExtensions
  let testA := p.fundedBP < 6500 && p.shortAssetsAndContributionsSevenYearsNonforfeitable
  let testB := d.any (· ≤ if p.fundedBP ≤ 6500 then 4 else 3)
  let testC := p.costAndUnfundedInterestExceedContributions && p.inactiveBenefitPVHigher && d.any (· ≤ 4)
  let testD := p.shortAssetsAndContributionsFiveYearsAll
  let first := Statute.plusDays 89 q.firstDay
  let notice := Statute.plusDays 30 q.certification
  let rule := instructionIf st.isSome
  let elect := instructionIf p.timelyElectionProjectedCriticalFive
  let fix := instructionIf severe
  let stable := instructionIf p.previouslyNotAtRiskAndNormalProjectedYearTen
  [instructionIf (!q.planAt20060716) "Outside July 16, 2006 scope." ++ reviewIf (q.planAt20060716 && st.isNone) "Verify plan year and actuarial certification.",
   instructionIf impaired "Endangered status.",
   instructionIf impaired "Implement improvement plan.",
   instructionIf impaired "Observe adoption and improvement restrictions.",
   fix "Critical status.",
   fix "Implement rehabilitation.",
   fix "Observe adoption and rehabilitation restrictions.",
   instructionIf declining "Critical and declining.",
   instructionIf declining "All rehabilitation duties.",
   instructionIf declining "May amend for authorized suspension only.",
   instructionIf (q.aid.applying || receivedAssistance q.aid q.firstDay) "Special assistance rules.",
   rule "Determine status each year.",
   instructionIf impaired "Outside critical and ten-year exception.",
   ratioIf (p.fundedBP<8000) p.fundedBP 10000,
   instructionIf (p.firstDeficiencyWithExtensions.any (· ≤ 6)) "Deficiency through sixth succeeding year with extensions.",
   instructionIf (st == some .serious) "Both endangered tests met.",
   instructionIf (critical p) "At least one objective critical test.",
   instructionIf testA "Low ratio and cash shortfall.",
   ratioIf testA p.fundedBP 10000,
   instructionIf testA "Aggregate available value.",
   instructionIf testA "Market assets.",
   instructionIf testA "PV of seven years employer payments assuming continuing terms.",
   instructionIf testA "Less than seven years vested benefit PV plus administration.",
   instructionIf testB "Deficiency ignoring extensions.",
   instructionIf (d == some 0) "Current deficiency.",
   countIf testB (if p.fundedBP ≤ 6500 then 4 else 3),
   instructionIf testC "Cost, inactive liability and deficiency together.",
   instructionIf testC "Normal plus interest on prior unfunded liability exceeds receipts.",
   instructionIf testC "Compare current anticipated employer and employee PV.",
   instructionIf testC "Inactive vested PV above active.",
   instructionIf testC "Deficiency through fourth succeeding year excluding extensions.",
   instructionIf testD "Five-year deficiency of resources.",
   instructionIf testD "Market assets.",
   instructionIf testD "Five years employer payments assuming continuing terms.",
   instructionIf testD "Below benefits plus administration over same years.",
   dateIf q.planAt20060716 first ++ rule "Certify to Treasury and sponsor by day 90.",
   rule "Include potential endangered and future five critical years plus current decline.",
   rule "Report scheduled progress.",
   rule "Reasonable best opening estimates using latest of two sources.",
   rule "Annual report actuarial statement.",
   rule "Prior-year valuation.",
   rule "Asset assumptions.",
   rule "Reasonably anticipated payments on continuing agreements.",
   rule "Indefinite recent level only absent material adverse demographic change.",
   rule "Reasonable good-faith sponsor inputs for industry projections.",
   rule "Permitted relaxed projection for future critical years bars early entry election.",
   rule "Refine declining status forecast.",
   rule "Assume compliant employer continuation through applicable recovery if reasonable.",
   rule "Include prior continuing suspensions.",
   instructionIf (q.certification.stamp>first.stamp) "ERISA annual report failure treatment.",
   dateIf (impaired || severe) notice ++ rule "Notify participants, beneficiaries, bargaining parties, PBGC and Labor. Also notify Treasury of election.",
   fix "Explain risks.",
   fix "Adjustable benefit reductions.",
   fix "May affect commencements from initial notice.",
   stable "Notify bargaining parties and PBGC of endangered exception.",
   rule "Treasury and Labor prescribe model notice.",
   dateIf (q.projectedCriticalFive && !severe) notice ++ rule "Notify PBGC of unexercised projected critical eligibility.",
   elect "Forecast supports elective critical classification.",
   dateIf p.timelyElectionProjectedCriticalFive notice,
   elect "Current year initial critical year.",
   elect "Statutory exit required.",
   stable "Disregard endangered status.",
   stable "Project neither test ten years out.",
   stable "Prior year neither critical nor endangered.",
   countIf declining (if p.inactiveCountExceedsTwiceActive || p.fundedBP<8000 then 19 else 14) ++ instructionIf declining "Objective critical test and insolvency by stated future year.",
   instructionIf (deemedCriticalAid q) "Compliant assistance recipient deemed critical through last plan year ending in 2051."]
end TaxLaw.CorporateEarningsLaw
