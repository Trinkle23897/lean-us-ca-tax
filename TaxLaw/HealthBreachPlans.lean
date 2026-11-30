import TaxLaw.BenefitPenaltyDays

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

def breachAmount (b : Option BreachBill) (f : BreachBill → Nat) :=
  ratioIf b.isSome ((b.map f).getD 0 : Nat) 100

def breachDate (d : Option Date) := dateIf d.isSome (d.getD ⟨0,0,0⟩)

def breachBeginning (b : Option BreachBill) : TradeRows :=
  [[breachAmount b (·.dueCents),checkIf b.isNone "Establish one event, affected persons and 2025 failure days"],
   [breachAmount b (·.dailyCost.rawExposureCents)],[countIf b.isSome ((b.map (·.effectiveDays)).getD 0)],
   [breachDate (b.map (·.begins))],[breachDate (b.map (·.ends))]]

def breachAudit (x : BenefitBreach) (b : Option BreachBill) : TradeRows :=
  let floor := breachAmount b (·.dailyCost.examinationFloorCents)
  let examined := b.any (fun v => v.dailyCost.examinationFloorCents>0)
  [[floor],[countIf examined x.beneficiariesOfOneFailure],[breachDate x.examNoticeForRelevantPeriod],
   [traceIf examined "Failure in tax year under examination"],[floor],
   [valueIf (examined && x.moreThanDeMinimis && !b.any (fun v => v.payor==.designatedThirdPerson)) 15000]]

def causeRows (x : BenefitBreach) (b : Option BreachBill) (church : Bool) : TradeRows :=
  let cured := b.any (·.timelyRelief)
  [[countIf b.isSome ((b.map (·.daysOfDiligentIgnorance)).getD 0)],
   [traceIf cured "Cured in protected period"],[traceIf x.reasonableWithoutWillfulNeglect "Reasonable cause"],
   [traceIf (cured && !church) "Cure by day 30"]]

def groupPlanLimitRows (x : BenefitBreach) (b : Option BreachBill) (specialPlan : Bool) : TradeRows :=
  let q := b.bind (·.unspentCeilingCents)
  let employer := q.isSome && b.any (fun v => v.payor==.employer)
  let plan := q.isSome && b.any (fun v => v.payor==.plan)
  let value := fun ok => ratioIf ok (q.getD 0 : Nat) 100
  let cap := fun ok => valueIf ok 500000
  let percent := fun ok => ratioIf ok x.applicablePriorCombinedOutlay 10
  [[value q.isSome],[value employer],[percent employer],[cap employer],[checkIf employer "Coordinate taxable years under 1561"],
   [value plan],[percent plan],[cap plan],[checkIf plan "Aggregate funds for the same plan"],
   [value (employer && specialPlan)]]

def chapterHealthRows (x : ChapterHealth) : TradeRows :=
  let b := chapterHealthBill x
  let f := x.failure
  let relief := b.any (·.dailyCost.planExempt)
  let corrected := breachDate f.restoredFullyOn
  let plan := traceIf (b.any (fun v => v.payor==.plan)) "Plan liable"
  let special := x.multiEmployer || x.mewa
  breachBeginning b ++ breachAudit f b ++ [[traceIf x.church "No examination floor"]] ++
    causeRows f b x.church ++ [[breachDate x.endOfChurchCorrectionPeriod]] ++
    groupPlanLimitRows f b special ++
    [[ratioIf b.isSome f.waiverGrantedCents 100],[traceIf relief "Sole insurer failure exempt"],
     [countIf relief x.priorAverageStaff,countIf relief x.openingStaff],
     [countIf x.estimatedForNewEmployer x.priorAverageStaff],[traceIf x.predecessorIncluded "Include predecessor"],
     [traceIf x.healthInsuranceOnly "Insurance only"],[breachAmount b (·.dueCents)],
     [traceIf (b.any (fun v => v.payor==.employer)) "Employer liable"],[plan],
     [traceIf (x.mewa && x.failureOfRenewability9803) "MEWA liable"],[plan],
     [traceIf x.chapter100RequirementInEffect "Group health plan"],
     [traceIf special "Specified multiple employer"],[traceIf x.multiEmployer "Multiemployer"],
     [traceIf x.mewa "MEWA"],[corrected],[corrected],[corrected],
     [traceIf x.pharmacyContract9826Only "Section 9826 plan-year rule starts after 2025"]]

def reductionNoticeRows (x : ReductionNotice) : TradeRows :=
  let b := reductionBill x
  let f := x.failure
  let required := x.mandatory
  let notice := breachDate x.furnished
  let n := countIf required f.beneficiariesOfOneFailure
  let limit := b.bind (·.unspentCeilingCents)
  let charge := breachAmount b (·.dueCents)
  let plan := traceIf required "Applicable amendment"
  [[charge],[breachAmount b (·.dailyCost.rawExposureCents)],[breachDate (b.map (·.begins)),breachDate (b.map (·.ends))],
   [countIf b.isSome ((b.map (·.daysOfDiligentIgnorance)).getD 0)],
   [traceIf (b.any (·.timelyRelief)) "Diligent 30-day cure"],
   [traceIf f.diligentIssuingNotice "Diligence issuing notice"],[notice],
   [ratioIf limit.isSome (limit.getD 0 : Nat) 100],[checkIf limit.isSome "Align group years under 1561"],
   [ratioIf b.isSome f.waiverGrantedCents 100],[charge],[traceIf (!x.multiEmployer) "Employer liable"],
   [traceIf x.multiEmployer "Plan liable"],[plan,n],
   [traceIf x.adequateToAllIncludingUnionContributors "Understandable notice to individuals, organizations and employers"],
   [countIf (x.accruedParticipants<100) x.accruedParticipants],[traceIf x.choicePlan "Participant choice"],
   [notice,countIf required x.lead],[traceIf x.designatedInWriting "Written designee"],
   [traceIf (x.noticePreAdoption && !x.laterMaterialChange) "Pre-adoption notice sufficient"],
   [n],[n],[countIf required (f.beneficiariesOfOneFailure-x.alternatePayeesAffected)],
   [countIf required x.alternatePayeesAffected],[plan],[plan],[traceIf x.definedBenefit401 "Defined benefit plan"],
   [traceIf x.individualAccountFunding412 "Individual account subject to funding"],
   [traceIf x.governmentOrUnelectedChurch "Excluded plan"],
   [traceIf x.reducesEarlyRetirement "Treat as future accrual reduction"],[traceIf x.approvedElectronic "Approved technology"]]

end TaxLaw.BusinessCreditsLaw
