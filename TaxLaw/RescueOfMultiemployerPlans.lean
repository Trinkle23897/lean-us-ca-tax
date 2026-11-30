import TaxLaw.SafeguardsBeforePlanSuspension

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw California

def limitsOnRecoveryRows (q : UnionRecovery) : List Finding :=
  let criticalPlan := (unionStatus2025 q).any rehab
  let criticalRule := instructionIf criticalPlan
  let rule := instructionIf true
  let p := q.contribution
  List.flatten [[criticalRule "Ban inconsistent amendments after adoption.",
   criticalRule "Increases require new contributions and certified scheduled recovery.",
   criticalRule "Stop prohibited distributions from initial critical notice.",
   criticalRule "Excess over statutory annuity benchmark.",
   criticalRule "Insurer commitment.",
   criticalRule "Prescribed other payments.",
   criticalRule "Allow §411(a)(11) and retroactive benefit make-ups."],
    whenPlanApplies criticalPlan unionPendingAdoption,
    [rule "Ignore reductions in withdrawal valuation, except withdrawal more than ten years after declining-status suspension.",
   rule "Ignore surcharge in allocation and highest rate except attribution methods.",
   rule "Similarly disregard improvement and rehabilitation contributions outside work or employment increases.",
   rule "Presume increases corrective unless volume or permitted benefit improvement.",
   rule "End adjustments at exit agreement expiry, retaining disregard for covered years in highest rate.",
   rule "PBGC simplified withdrawal methods.",
   rule "Board member may compel expedited resolution if disagreement persists within 60 days of adoption deadline.",
   rule "Treat mixed employer's nonbargained workers under first expiring agreement as of entry.",
   rule "Treat purely nonbargained employer as bargaining party, term ending next plan-year start after schedule.",
   rule "Apply plan definitions.",
   rule "Bargaining party.",
   rule "Contributing employer.",
   rule "§404(c) settlor association instead for qualifying plans.",
   rule "Representative employee organization.",
   ratioIf true p.outlook.fundedBP 10000,
   rule "Asset numerator under §431(c)(2).",
   rule "Accrued liability denominator under §431(c)(3).",
   rule "Use §431 deficit.",
   rule "Active in covered service.",
   rule "Inactive test.",
   rule "Outside covered service.",
   rule "Pay status or vested benefit.",
   rule "Identify pay status.",
   rule "Participant or beneficiary paid qualifying retirement or survivor benefit during current year.",
   rule "Include prescribed entitled persons.",
   rule "Apply ERISA contribution duty.",
   rule "Use unit credit for normal cost, accrued liability and funded improvement.",
   rule "Common sponsor definition for §§431, 432, 4971(g).",
   rule "Maintaining representative group.",
   rule "§404(c) bargaining parties instead.",
   rule "Commencement at annuity start or first actual retroactive payment."]]

def specialAidRows (q : UnionRecovery) : List Finding :=
  let s := q.aid
  let award := receivedAssistance s q.firstDay
  let due := s.effectiveAward.map (fun d => ISO.afterMonths d 3)
  let applyRule := instructionIf s.applying
  let awarded := instructionIf award
  let pay := award && s.inPayAtEffectiveAward
  let qualified := specialAssistanceQualifies s
  let rate := s.allowedThirdSegmentBP+200
  [applyRule "Eligible applicant.",
   applyRule "Use ERISA application.",
   applyRule "Describe reinstatement of approved suspensions.",
   applyRule "Financial assistance assumptions.",
   ratioIf s.applying (min s.pre2021InterestBP rate) 10000,
   applyRule "Use other assumptions at last pre-2021 certification.",
   ratioIf s.applying rate 10000 ++ applyRule "Unstabilized third segment in filing or prior three months plus two percentage points.",
   applyRule "Explain and disclose proposed unreasonable assumption replacements, preserving required interest.",
   applyRule "Send priority request also to Treasury.",
   awarded "Recipient duties.",
   awarded "Restore suspended benefits and repay prior suspensions.",
   optionalDate (s.effectiveAward.map (fun d => {d with day := 1})) ++ awarded "Reinstate §432(e)(9) and ERISA §4245(a) benefits in effective month.",
   amountIf pay s.previouslySuspended,
   optionalDate (due.filter (fun _ => pay && !s.inInstallments)) ++ amountIf (pay && !s.inInstallments) s.previouslySuspended,
   optionalDate (due.filter (fun _ => pay && s.inInstallments)) ++ shareIf (pay && s.inInstallments) s.previouslySuspended 60 ++ awarded "Start within three months. No interest adjustment.",
   awarded "Segregate for benefits or expenses. Investment grade or other authorized investments.",
   awarded "PBGC may reasonably restrict improvements, assets, contributions, expenses and withdrawal liability.",
   awarded "PBGC conditions may not impose specified changes.",
   awarded "Prospective benefit reductions.",
   awarded "Governance.",
   awarded "Funding rules.",
   awarded "Ignore assistance for §431 contributions.",
   awarded "Apply §418E on subsequent insolvency.",
   awarded "No new suspension application.",
   instructionIf qualified "Financial assistance eligibility shown." ++ reviewIf (s.applying && !qualified) "Supply qualifying plan-year evidence.",
   instructionIf ((eligibleHistoricalYears s).any (·.declining)) "Declining in 2020 through 2022 starts.",
   instructionIf s.priorSuspensionApprovedAsOf20210311 "Approved suspension by March 11, 2021.",
   instructionIf (criticalForAid s) "Certified critical, below 40% modified funding and below two active per three inactive.",
   instructionIf s.continuouslyInsolventFromAfter20141216Through20210311AndUnterminated "Continuing unterminated insolvency at enactment after December 16, 2014.",
   instructionIf qualified "Use current ERISA asset value divided by §431 current liability.",
   applyRule "PBGC coordinates with Treasury.",
   applyRule "For suspended plans.",
   applyRule "Consult on reinstatement.",
   applyRule "Consult on assistance amount, repayment choice and projected 2051 funding.",
   applyRule "Consult on proposed assumption changes.",
   applyRule "Consult on temporary priority related to status or suspensions."]

def suspensionAt77 : ParticipantSuspension :=
  ⟨⟨1947,12,15⟩,⟨2025,6,1⟩,200000,100000,70000,false,10000,true,true,true,true,14000,7000,1400000000,false,true⟩

def aidTerm (funded : Bool) : UnionSpecialAid :=
  ⟨[⟨2021,true,false,450,1000,50,90⟩,⟨2022,false,false,390,1000,60,90⟩],false,false,false,
   if funded then some ⟨2025,1,1⟩ else none,true,730,540,true,12000,true⟩

def specialUnion (funded : Bool) : UnionRecovery :=
  ⟨true,⟨2025,1,1⟩,unionDues 2,false,⟨2025,3,25⟩,some ⟨2025,4,15⟩,some ⟨2026,4,30⟩,
   6500,false,false,false,false,false,false,false,false,some suspensionAt77,aidTerm funded⟩

def impairedUnion : UnionRecovery :=
  let x := specialUnion false
  {x with contribution := {x.contribution with outlook := firstCritical 7001},
          initialSerious := true, initialFundedBP := 7001, suspension := none}

def allUnionRecovery (q : UnionRecovery) : List Finding :=
  let s := unionStatus2025 q
  List.flatten [planStatusRows q,
    whenPlanApplies (pensionDanger s) (improvementBenchmarks q),
    whenPlanApplies (s.any rehab || q.previouslyCritical || q.priorExitByAutomaticExtension)
      (rehabilitationMeasures q),
    whenPlanApplies q.suspension.isSome (suspensionProtections q (q.suspension.getD suspensionAt77)),
    limitsOnRecoveryRows q, specialAidRows q]

theorem aid_and_age_change_permitted_suspension :
    specialAssistanceQualifies (aidTerm true) ∧
    currentSuspensionLimit (specialUnion false) = some 35000 ∧
    currentSuspensionLimit (specialUnion true) = some 0 ∧
    unionSurcharge (specialUnion true) = some 12500 ∧
    limitForOlderWorkers {suspensionAt77 with disability := true} = 0 := by decide +kernel

theorem rejection_threshold_and_indexed_systemic_test :
    let denied := {suspensionAt77 with rejecting := 7001, overrideAuthorized := true}
    !rejectsSuspension suspensionAt77 ∧
    !suspensionAuthorized {denied with aidPVIfDenied := 1441000000} ∧
    suspensionAuthorized {denied with aidPVIfDenied := 1441000001} := by decide +kernel

theorem above_seventy_requires_additional_certificate :
    unionStatus2025 impairedUnion = some .serious ∧ improvementRateBP impairedUnion = 7991 ∧
    improvementRateBP {impairedUnion with inabilityTimelyCertifiedAndStillEffective := true} = 7601 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
