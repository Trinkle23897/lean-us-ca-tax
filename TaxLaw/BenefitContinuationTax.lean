import TaxLaw.ContinuationTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def continuationCoverageRows (x : ContinuationPlan) (r : Option ContinuationBill) : TradeRows :=
  let q := x.coverage
  let t := (r.filter (fun y => y.planSubject && y.coverage.qualifies)).map (·.coverage)
  let yes := t.isSome
  let event := fun kind => traceIf (yes && q.event==kind) "Coverage lost in qualifying event"
  let person := fun kind => traceIf (yes && q.beneficiary==kind) "Qualified beneficiary"
  let apply := traceIf yes "Opportunity to elect identical group coverage"
  let period := breachDate (t.bind (·.termEnd))
  let job := q.event==.jobOrHours
  let bankruptcy := q.event==.bankruptcy
  let disabled := t.any (·.disabilityExtension)
  let second := t.any (·.secondExtension)
  let cut := t.bind (·.firstPermittedEnd)
  let endAt := fun d : Option Date => breachDate (if d==cut then cut else none)
  let charge := ratioIf yes ((t.map (·.maxPremiumCents)).getD 0 : Nat) 100
  let expired := traceIf false "Temporary extension ended by 2014"
  let term := [[apply],[apply],[apply],[dateIf yes q.start,breachDate cut],
    [countIf (yes && job && !second) (if disabled then 29 else 18)],
    [countIf second 36],[event .bankruptcy,breachDate (if bankruptcy then t.bind (·.termEnd) else none)],
    [countIf (yes && !job && !bankruptcy) 36],[expired],[expired],
    [breachDate q.employeeMedicareBeforeTermination,period],[countIf disabled 29],
    [endAt q.employerEndsAllCoverage],[endAt q.lossForNonpaymentAfterGrace,countIf yes 30],
    [breachDate q.elected],[endAt q.newGroupCoverageWithoutExclusion],[endAt q.beneficiaryMedicareStarts],
    [breachDate ((q.disability.bind (·.noLongerDisabled)).map releaseMonth)],
    [charge],[charge],[traceIf yes "Allow monthly payment"],
    [charge,breachDate (t.bind (·.firstPaymentNotBefore))],[traceIf yes "No insurability conditions"],
    [countIf (yes && cut.isSome && cut==t.bind (·.termEnd)) 180],
    [dateIf yes q.occurred],[event .death],[event .jobOrHours],[event .divorce],[event .medicare],
    [event .dependentLoss],[event .bankruptcy],[dateIf (yes && bankruptcy) q.coverageLost]]
  let insured := match q.premium with | .insured _ => true | _ => false
  let trend := match q.premium with | .previous .. => true | _ => false
  let cost := valueIf yes ((t.map (·.monthlyApplicable)).getD 0 : Nat)
  let historical := traceIf (yes && trend) "Apply prior cost method"
  let skilled := traceIf (yes && !insured && !trend) "Reasonable actuarial estimate"
  let increase := match q.premium with
    | .previous _ before now _ => ratioIf (yes && trend) ((now:Int)-before) before
    | _ => ratioIf false 0 1
  let premium := [[cost],[cost],[traceIf (yes && !insured) "Self-insured"],
    [skilled],[skilled],[skilled],[historical],[historical],[increase],
    [checkIf q.premium.price.isNone "Use actuarial method after significant change"],[countIf yes 12]]
  let election := breachDate (t.map (·.electionCannotEndBefore))
  let special := t.bind (·.specialTAAWindow)
  let first := breachDate (special.map (·.1))
  let ends := breachDate (special.map (·.2))
  let loss := dateIf yes q.coverageLost
  let specialLoss := dateIf special.isSome q.coverageLost
  let household := q.beneficiary==.spouse || q.beneficiary==.employee
  let window := [[election],[election],[loss],[countIf yes 60],[election],[loss],
    [breachDate q.beneficiaryNotified],[traceIf (yes && household && q.elected.isSome) "Include others by default"],
    [first,ends],[first],[first],[specialLoss],[first],
    [traceIf special.isSome "Ignore interval for 63-day tests"],[first],[first],
    [checkIf special.isSome "TAA status under section 35"],[ends],[specialLoss]]
  let toAdmin := breachDate (t.map (·.notifyAdministratorBy))
  let delivery := breachDate (t.bind (·.notifyBeneficiaryBy))
  let startOnLoss := dateIf (yes && q.bothPeriodsFromLoss) q.coverageLost
  let retired := yes && bankruptcy && q.retiredAtBankruptcyLoss
  let repaired := breachDate (x.provenBreach.bind (·.restoredFullyOn))
  term ++ premium ++ window ++
    [[delivery],[traceIf yes "Initial notice to employee and spouse"],
     [toAdmin],[toAdmin,breachDate (q.disability.map (·.reportedToPlan)),
      breachDate ((q.disability.bind (·.noLongerDisabled)).map (Statute.plusDays 30))],
     [delivery],[traceIf (yes && !q.workerNotice) "Employer event"],
     [traceIf (yes && q.workerNotice) "Beneficiary event"],[delivery],
     [delivery,checkIf x.multiEmployer "Apply multiemployer terms and co-residing spouse notice"],
     [person .employee],[startOnLoss],[startOnLoss],[startOnLoss],[apply],[apply],
     [person .spouse],[person .dependent],[person .bornOrAdoptedDuringCoverage],[person .employee],
     [traceIf q.excludedAlienEmployment "Employee and family excluded"],
     [traceIf retired "Retired at substantial elimination"],[person .spouse],[person .dependent],[person .survivingSpouse],
     [traceIf x.groupHealthOtherThanLongTermCare "Group health plan"],[toAdmin],
     [repaired],[repaired],[repaired],[checkIf x.provenBreach.isSome "Use most favorable elected coverage"]]

def continuationRows (x : ContinuationPlan) : TradeRows :=
  let r := continuationBill x
  let b := r.bind (·.assessment)
  let f := x.provenBreach.getD {missedBenefit with
    reasonableWithoutWillfulNeglect := false,examNoticeForRelevantPeriod := none,restoredFullyOn := none}
  let request := x.validWrittenContinuationRequestToEquivalentProvider
  let third := b.any (fun v => v.payor==.designatedThirdPerson)
  let party := traceIf third "Responsible third party"
  let written := breachDate request
  let headRows := breachBeginning b ++ [[breachDate f.restoredFullyOn],[breachDate (r.bind (·.coverage.lastPenaltyDate))],
    [breachDate (if third && !x.writtenAssumption then request.map (Statute.plusDays 45) else none)]]
  headRows ++ breachAudit f b ++ causeRows f b false ++
    [[valueIf (b.isSome && f.beneficiariesOfOneFailure==1) 100],
     [valueIf (b.isSome && f.beneficiariesOfOneFailure>1) 200]] ++
    groupPlanLimitRows f b x.multiEmployer ++
    [[valueIf (third && f.reasonableWithoutWillfulNeglect) 2000000],[ratioIf b.isSome f.waiverGrantedCents 100],
     [traceIf (r.any (fun a => !a.planSubject)) "No tax"],[countIf (x.largestEmployerPriorTypical<20) x.largestEmployerPriorTypical],
     [traceIf x.government "Government plan"],[traceIf x.church "Church plan"],
     [breachAmount b (·.dueCents)],[traceIf (b.any (fun v => v.payor==.employer)) "Employer liable"],
     [traceIf (b.any (fun v => v.payor==.plan)) "Plan liable"],[party],
     [traceIf (third && x.writtenAssumption) "Written assumption"],[party],[written],[written],[written],
     [traceIf (x.coverage.workerNotice && request.isSome) "Beneficiary request possible"],[written]] ++
    continuationCoverageRows x r

inductive NoticeFailures where
  | cobra (facts : ContinuationPlan)
  | health (facts : ChapterHealth)
  | pension (facts : ReductionNotice)
  deriving Repr, ToJson, FromJson

def continuationTaxPlan : NoticeFailures → Plan TradeEffect
  | .cobra x => ⟨"US:4980B",continuationRows x⟩
  | .health x => ⟨"US:4980D",chapterHealthRows x⟩
  | .pension x => ⟨"US:4980F",reductionNoticeRows x⟩

abbrev continuationTaxRule := readPlan continuationTaxPlan
theorem continuationTax_cases (k : String) (x : NoticeFailures) (v : Judgments TradeEffect) :
    resolve (continuationTaxRule k) x = some v ↔ permits (continuationTaxRule k) x v :=
  prescribed_effect _ _ _


inductive BenefitsResult where
  | continuing (bill : ContinuationBill)
  | assessment (bill : BreachBill)
  deriving Repr, DecidableEq, ToJson

def assessedBenefits : NoticeFailures → Option BenefitsResult
  | .cobra x => (continuationBill x).map .continuing
  | .health x => (chapterHealthBill x).map .assessment
  | .pension x => (reductionBill x).map .assessment

def noticeAssessmentRule (k : String) (x : NoticeFailures) : Option (Resolution BenefitsResult) := do
  guard (k == (continuationTaxPlan x).source)
  let r ← assessedBenefits x
  return .onlyWhen true r r

theorem noticeAssessment_exact (k : String) (x : NoticeFailures) (r : BenefitsResult) :
    resolve (noticeAssessmentRule k) x = some r ↔ permits (noticeAssessmentRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
