import TaxLaw.CompanyBusinessTests
import TaxLaw.WhoFundsThePlan
import TaxLaw.HardshipFundingWaivers
import TaxLaw.AnnualFundingShortfall

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw California

structure RetroactiveBenefitTerms where
  yearEnd : Date
  amendment : Date
  firstDayElection : Bool
  noOpeningBenefitReduction : Bool
  reductionAtAdoption : Bool
  necessaryToExtentReduced : Bool
  noticeFiledAndNoDisapprovalIn90Days : Bool
  noticeFiledAndApprovedForHardship : Bool
  deriving Repr, ToJson, FromJson

def retroDateLimit (x : RetroactiveBenefitTerms) (multi : Bool) :=
  if multi then ISO.afterMonths x.yearEnd 24
  else Statute.plusDays 14 (ISO.afterMonths (Statute.plusDays 1 x.yearEnd) 2)

def treatAsOpeningTerms (x : RetroactiveBenefitTerms) (multi : Bool) :=
  let finalDate := retroDateLimit x multi
  x.firstDayElection && x.noOpeningBenefitReduction && x.yearEnd.valid2025 &&
    x.amendment.valid && x.yearEnd.stamp < x.amendment.stamp && x.amendment.stamp ≤ finalDate.stamp &&
    (!x.reductionAtAdoption || (x.necessaryToExtentReduced &&
      (x.noticeFiledAndNoDisapprovalIn90Days || x.noticeFiledAndApprovedForHardship)))

structure PlanFundingNeed where
  scope : FundingPlan
  beforeWaiver : EmployeePlan.FundType
  application : Option WaiverRequest
  decision : Nat
  increase : IncreaseDuringWaiver
  aggregateUnpaidIfPendingDenied : Nat
  waiverInstallmentPV : Nat
  unpaidExtended433 : Nat
  singleEmployerERISA : Bool
  amendment : Option RetroactiveBenefitTerms
  deriving Repr, ToJson, FromJson

def statutoryFundingKind : EmployeePlan.FundType → Option FundingDB
  | .multi _ => some .collective
  | .company _ => some .company
  | .csec _ => some .cooperative
  | .purchase .. => none

def increaseBarsRelief (q : PlanFundingNeed) :=
  restrictedIncrease {q.increase with multiemployer := statutoryFundingKind q.beforeWaiver == some .collective}

def appliedWaiverAmount (q : PlanFundingNeed) : Option Nat := do
  if !applies412 q.scope || increaseBarsRelief q then return 0
  let some w := q.application | if q.decision == 0 then some 0 else none
  let kind := statutoryFundingKind q.beforeWaiver
  guard (kind.getD .company == w.kind)
  let usable ← waiverCeiling {w with timelyFifteenthThirdMonthAndGroupTest :=
    kind.isNone || w.timelyFifteenthThirdMonthAndGroupTest}
  guard (q.decision ≤ usable)
  return min q.decision (EmployeePlan.currentShortfall q.beforeWaiver)

def remainingFundingGap (q : PlanFundingNeed) : Option Nat := do
  if !applies412 q.scope then return 0
  let waived ← appliedWaiverAmount q
  return EmployeePlan.currentShortfall q.beforeWaiver - waived

def fundingReliefRows (q : PlanFundingNeed) : List Finding :=
  let p := q.scope
  let i := p.insurance
  let on := applies412 p
  let kind := statutoryFundingKind q.beforeWaiver
  let multi := kind == some .collective
  let single := kind == some .company
  let csec := kind == some .cooperative
  let soleDB := kind.isSome && !multi
  let who := (owesAndHistoricalTest {p with criticalMultiRehabAdoptedAndCompliant :=
    multi && p.criticalMultiRehabAdoptedAndCompliant}).1
  let unmet := remainingFundingGap q
  let waived := appliedWaiverAmount q
  let approved := waived.any (· > 0)
  let request := q.application.filter (fun _ => on)
  let pending := instructionIf request.isSome
  let small := underSecurityMinimum (q.aggregateUnpaidIfPendingDenied,q.waiverInstallmentPV,q.unpaidExtended433)
  let exposure := on && q.singleEmployerERISA && soleDB
  let protectedPlan := instructionIf (exposure && !small)
  let retro := q.amendment.filter (fun _ => on)
  let coveredInsurance := instructionIf i.exclusivelyIndividualContracts
  [instructionIf (on && unmet == some 0) "Minimum funding satisfied." ++ instructionIf (on && unmet.any (· > 0)) "Minimum funding unmet." ++ reviewIf unmet.isNone "Check waiver decision, limits and aggregate data.",
   optionalAmount (unmet.filter (fun _ => on)),
   optionalAmount (unmet.filter (fun _ => on && single)),
   optionalAmount (unmet.filter (fun _ => on && kind.isNone)),
   optionalAmount (unmet.filter (fun _ => on && multi)),
   optionalAmount (unmet.filter (fun _ => on && csec)),
   instructionIf (who == .employer || who == .jointAndSeveral) "Contributing employer responsible.",
   instructionIf (who == .jointAndSeveral) "Each controlled group member jointly and severally liable.",
   instructionIf (who == .rehabException) "Employer payment duty suspended during compliant critical rehabilitation.",
   pending "Test business hardship and aggregate effects.",
   ratioIf (request.isSome && !single && kind.isSome) 1 10 ++ pending "Require substantial hardship, temporary except for multiemployer.",
   instructionIf (request.any (·.adverseToParticipantsInAggregate)) "Adverse aggregate interests established.",
   countIf request.isSome (if multi then 5 else 3) ++ pending "Maximum in any 15 consecutive plan years. Treasury discretion.",
   optionalAmount (waived.filter (· > 0)),
   instructionIf (approved && single) "Reduce current requirement, amortize under §430(e).",
   instructionIf (approved && multi) "Credit and amortize under §431(b).",
   instructionIf (approved && csec) "Credit and amortize under §433(b).",
   optionalAmount (request.map (·.amountFromPriorWaiver)) ++ pending "Exclude prior waiver installments from relief.",
   pending "Assess hardship factors.",
   pending "Economic loss.",
   pending "Unemployment or underemployment in industry and area.",
   pending "Depressed or declining industry sales and profits.",
   pending "Continuation depends on waiver.",
   optionalAmount (waived.filter (fun _ => on)),
   protectedPlan "Treasury may require security on waiver or §433(d) extension.",
   protectedPlan "Only PBGC or directed contributing sponsor or group member perfects and enforces.",
   protectedPlan "Before grant, modification or extension consult PBGC.",
   protectedPlan "Provide information to PBGC.",
   protectedPlan "Notify completed application.",
   countIf (exposure && !small) 30 ++ protectedPlan "Allow comment after receipt.",
   protectedPlan "Consider affected views.",
   protectedPlan "Include PBGC comments.",
   protectedPlan "Include representative employee organizations.",
   protectedPlan "Protect return information under §6103(p).",
   amountIf exposure (q.aggregateUnpaidIfPendingDenied+q.waiverInstallmentPV+q.unpaidExtended433),
   amountIf exposure q.aggregateUnpaidIfPendingDenied,
   amountIf exposure q.waiverInstallmentPV,
   amountIf exposure q.unpaidExtended433,
   instructionIf (exposure && small) "Security and PBGC consultation paragraph excepted below one million.",
   instructionIf exposure "Include increase if all pending waivers and extensions denied.",
   instructionIf (request.isSome && soleDB) "Apply by day 15 of third month after close.",
   instructionIf (request.isSome && soleDB && p.controlledGroupBCMO) "Dual hardship test.",
   pending "Test employer hardship.",
   instructionIf (request.isSome && soleDB && p.controlledGroupBCMO) "Test controlled group as one.",
   pending "Treasury may omit immaterial industry analysis.",
   pending "Show notice to each affected party including liability and guaranteed benefit funding.",
   pending "Consider relevant affected party information.",
   instructionIf (on && increaseBarsRelief q) "Prohibited liability increase ends waiver or extension from year of adoption.",
   instructionIf (on && q.increase.increasesLiabilityAsSpecified) "Test amendment exceptions.",
   instructionIf (on && q.increase.reasonableDeMinimisAsDetermined) "Reasonable minor increase approved.",
   instructionIf (on && q.increase.onlyRepeals412d2) "Repeal of retroactive amendment permitted.",
   instructionIf (on && q.increase.requiredForQualification) "Amendment required for qualification.",
   instructionIf on "Funding method and plan year changes require approval.",
   instructionIf retro.isSome "Test retroactive amendment.",
   optionalDate (retro.map (fun z => retroDateLimit z multi)),
   instructionIf (retro.any (·.noOpeningBenefitReduction)) "Opening accrued benefit preserved.",
   instructionIf (retro.any (fun z => z.reductionAtAdoption && z.necessaryToExtentReduced)) "Necessary reduction only.",
   instructionIf (retro.any (fun z => treatAsOpeningTerms z multi)) "Deemed adopted first day. Approval of reductions requires hardship and unavailable or inadequate waiver or applicable extension.",
   instructionIf p.controlledGroupBCMO "Aggregate §414(b), (c), (m), (o).",
   instructionIf on "Qualified or determined plan since effective ERISA year.",
   instructionIf p.qualifiesOrDetermined401a403aSinceEffectiveYear "Include qualifying §401(a) trust.",
   instructionIf p.qualifiesOrDetermined401a403aSinceEffectiveYear "Include qualifying §403(a) plan.",
   instructionIf (!on) "Outside minimum funding.",
   instructionIf p.profitSharingOrStockBonus "Profit sharing or stock bonus exception.",
   instructionIf (insuredOnly i) "Insurance exception.",
   instructionIf p.public414d "Public plan exception.",
   instructionIf p.churchWithout410dElection "Nonelecting church exception.",
   instructionIf (!p.employerContributionsProvidedAfterSep21974) "Employer contribution exception.",
   instructionIf p.under501c8Or9WithoutEmployerContributions "Fraternal or VEBA exception.",
   instructionIf (original401 p) "Require §401(a)(7) as of September 1, 1974.",
   instructionIf (insuredOnly i) "Contract exception established.",
   coveredInsurance "Exclusively individual contracts.",
   coveredInsurance "Level premiums start at entry or increase and end by retirement.",
   coveredInsurance "Match normal benefits guaranteed by licensed carrier to extent paid.",
   coveredInsurance "Timely payment for all years or reinstatement.",
   instructionIf i.rightsEverPledgedThisYear "Disqualifying security interest.",
   instructionIf i.anyPolicyLoanDuringYear "Disqualifying outstanding loan.",
   instructionIf i.equivalentExclusiveGroupAsDetermined "Equivalent exclusive group contracts recognized.",
   instructionIf p.lastPlanYearOfCoveredMultiTermination.isSome "Covered multiemployer termination retains funding through year-end."]

def groupReliefExample : PlanFundingNeed :=
  ⟨oldGroup 2025,.multi ⟨1000000,200000,7000⟩,some (groupDifficulty 4),735000,
    ⟨false,true,true,false,false,false,false,false⟩,800000,0,0,false,none⟩

theorem prior_waiver_keeps_part_of_shortfall :
    remainingFundingGap groupReliefExample = some 65000 ∧
    remainingFundingGap {groupReliefExample with decision := 735001} = none ∧
    remainingFundingGap {groupReliefExample with increase :=
      {groupReliefExample.increase with increasesLiabilityAsSpecified := true}} = some 800000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
