import TaxLaw.HealthBreachPlans

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

inductive ContinuationEvent where
  | death | jobOrHours | divorce | medicare | dependentLoss | bankruptcy
  deriving DecidableEq, Repr, ToJson, FromJson

inductive BeneficiaryKind where
  | employee | spouse | dependent | bornOrAdoptedDuringCoverage | survivingSpouse
  deriving DecidableEq, Repr, ToJson, FromJson

structure COBRADisability where
  onsetDuringOrBeforeFirst60 : Bool
  titleIIOrXVIDetermination : Date
  reportedToPlan : Date
  latestPermittedNotification : Option Date := none
  disabledBeneficiaryRemainsCovered : Bool
  noLongerDisabled : Option Date := none
  deriving Repr, ToJson, FromJson

inductive ComparableCost where
  | insured (monthlyFull : Nat)
  | actuarial (monthlyFull : Nat)
  | previous (monthlyComparable deflatorIndexPrior deflatorIndexNow : Nat) (significantChange : Bool)
  deriving Repr, ToJson, FromJson

def ComparableCost.price : ComparableCost → Option Nat
  | .insured n | .actuarial n => some n
  | .previous n old now changed =>
    if old==0 || now==0 || changed then none else some (DRD.ratio now old n)

structure ContinuationFacts where
  event : ContinuationEvent
  occurred : Date
  coverageLost : Date
  bothPeriodsFromLoss : Bool := false
  grossMisconduct : Bool := false
  beneficiary : BeneficiaryKind
  coveredPreviousDayOrQualifyingChild : Bool
  retiredAtBankruptcyLoss : Bool := false
  lossDueToEvent : Bool
  excludedAlienEmployment : Bool := false
  employeeMedicareBeforeTermination : Option Date := none
  actualDeathForBankruptcyPeriod : Option Date := none
  disability : Option COBRADisability := none
  /-- A second nonbankruptcy event that would have caused loss and was timely reported. -/
  secondEvent : Option Date := none
  administratorNotified : Option Date := none
  beneficiaryNotified : Option Date := none
  employedAsOwnAdministrator : Bool := false
  multiEmployerPlanDays : Option (Nat × Nat) := none
  elected : Option Date := none
  nonelectingTAAMonth : Option Date := none
  employerEndsAllCoverage : Option Date := none
  lossForNonpaymentAfterGrace : Option Date := none
  newGroupCoverageWithoutExclusion : Option Date := none
  beneficiaryMedicareStarts : Option Date := none
  premium : ComparableCost
  inspectCoverageMonth : Nat := 1
  deriving Repr, ToJson, FromJson

def ContinuationFacts.start (x : ContinuationFacts) :=
  if x.bothPeriodsFromLoss then x.coverageLost else x.occurred

def ContinuationFacts.qualifies (x : ContinuationFacts) :=
  let bankruptcy := x.event==.bankruptcy
  let family := x.beneficiary != .employee &&
    (x.beneficiary != .survivingSpouse || bankruptcy)
  let personal := x.event==.jobOrHours || (bankruptcy && x.retiredAtBankruptcyLoss)
  x.lossDueToEvent && x.coveredPreviousDayOrQualifyingChild && !x.excludedAlienEmployment &&
    !(x.grossMisconduct && x.event==.jobOrHours) &&
    (family || (x.beneficiary==.employee && personal)) &&
    (!bankruptcy || ((ISO.afterMonths x.coverageLost 12).stamp≥x.occurred.stamp &&
                        x.coverageLost.stamp≤(ISO.afterMonths x.occurred 12).stamp))

def ContinuationFacts.workerNotice (x : ContinuationFacts) :=
  x.event==.divorce || x.event==.dependentLoss

def earliestCoverage (dates : List (Option Date)) :=
  (dates.filterMap id).foldl (fun minimum d => some (soonerDate (minimum.getD d) d)) (none : Option Date)

def releaseMonth (d : Date) :=
  let start := Statute.plusDays 30 d
  ISO.afterMonths {start with day := 1} 1

def ContinuationFacts.extended (x : ContinuationFacts) :=
  x.event==.jobOrHours && x.disability.any (fun b =>
    let known := laterDate x.coverageLost b.titleIIOrXVIDetermination
    let deadline := laterDate (Statute.plusDays 60 known) (b.latestPermittedNotification.getD known)
    b.onsetDuringOrBeforeFirst60 && b.reportedToPlan.stamp≥b.titleIIOrXVIDetermination.stamp &&
      b.reportedToPlan.stamp≤deadline.stamp && b.reportedToPlan.stamp<(ISO.afterMonths x.start 18).stamp &&
      b.noLongerDisabled.all (fun d => d.stamp≥(ISO.afterMonths x.start 18).stamp))

structure ContinuationTerms where
  qualifies : Bool
  disabilityExtension : Bool
  secondExtension : Bool
  termEnd : Option Date
  firstPermittedEnd : Option Date
  lastPenaltyDate : Option Date
  notifyAdministratorBy : Date
  notifyBeneficiaryBy : Option Date
  electionCannotEndBefore : Date
  specialTAAWindow : Option (Date × Date)
  firstPaymentNotBefore : Option Date
  monthlyApplicable : Nat
  maxPremiumCents : Nat
  deriving Repr, DecidableEq, ToJson

def continuationTerms (x : ContinuationFacts) : Option ContinuationTerms := do
  let base ← x.premium.price
  let job := x.event==.jobOrHours
  let bankruptcy := x.event==.bankruptcy
  guard (x.occurred.valid && x.occurred.year≥2014 && x.coverageLost.valid &&
    (bankruptcy || x.coverageLost.stamp≥x.occurred.stamp) && x.inspectCoverageMonth>0 &&
    [x.employeeMedicareBeforeTermination,x.actualDeathForBankruptcyPeriod,x.secondEvent,x.administratorNotified,
     x.beneficiaryNotified,x.elected,x.nonelectingTAAMonth,x.employerEndsAllCoverage,
     x.lossForNonpaymentAfterGrace,x.newGroupCoverageWithoutExclusion,x.beneficiaryMedicareStarts].all (Option.all Date.valid) &&
    x.disability.all (fun b => b.titleIIOrXVIDetermination.valid && b.reportedToPlan.valid &&
       b.latestPermittedNotification.all Date.valid && b.noLongerDisabled.all Date.valid))
  let atStart := x.start
  let disabled := x.extended
  let firstPeriod := ISO.afterMonths atStart (if disabled then 29 else 18)
  let second := job && x.beneficiary != .employee &&
    x.secondEvent.any (fun d => atStart.stamp<d.stamp && d.stamp<firstPeriod.stamp)
  let basic := ISO.afterMonths atStart (EmployeePlan.cobraMonths job disabled second)
  let preMed := x.employeeMedicareBeforeTermination.filter (fun d =>
    job && x.beneficiary != .employee && d.stamp<x.occurred.stamp && (ISO.afterMonths d 18).stamp>x.occurred.stamp)
  let preLimit := preMed.map (fun d => ISO.afterMonths d 36)
  let deathPlus := if x.beneficiary==.employee || x.beneficiary==.survivingSpouse then 0 else 36
  let term := if bankruptcy then x.actualDeathForBankruptcyPeriod.map (fun d => ISO.afterMonths d deathPlus)
    else some (laterDate basic (preLimit.getD basic))
  let postElection := fun d : Date => x.elected.any (fun e => e.stamp<d.stamp)
  let endDisability := if !disabled || second then none else
    (x.disability.bind (·.noLongerDisabled)).map (fun d => laterDate (releaseMonth d) (preLimit.getD d))
  let beforePremium := earliestCoverage [term,x.employerEndsAllCoverage,endDisability,
    x.newGroupCoverageWithoutExclusion.filter postElection,
    x.beneficiaryMedicareStarts.filter (fun d => !bankruptcy && postElection d)]
  let deadline := Statute.plusDays 60 (laterDate x.coverageLost (x.beneficiaryNotified.getD x.coverageLost))
  let special := x.nonelectingTAAMonth.bind fun d =>
    let first := {d with day := 1}
    let last := soonerDate (Statute.plusDays 59 first) (ISO.afterMonths x.coverageLost 6)
    if first.stamp≤last.stamp then some (first,last) else none
  let noticeDays := x.multiEmployerPlanDays.getD (30,14)
  let inform := Statute.plusDays (if x.workerNotice then 60 else max 30 noticeDays.1)
    (if x.workerNotice then x.occurred else atStart)
  let delivery := if x.employedAsOwnAdministrator && !x.workerNotice then some (Statute.plusDays 44 atStart)
    else x.administratorNotified.map (Statute.plusDays (max 14 noticeDays.2))
  let disabilityPremium := disabled && x.disability.any (·.disabledBeneficiaryRemainsCovered) &&
    x.inspectCoverageMonth>18 && x.inspectCoverageMonth≤(if second then 36 else 29) &&
    !x.secondEvent.any (fun d => second && d.stamp<(ISO.afterMonths atStart 18).stamp)
  return ⟨x.qualifies,disabled,second,term,earliestCoverage [beforePremium,x.lossForNonpaymentAfterGrace],
    beforePremium.map (fun d => ISO.afterMonths d 6),inform,delivery,deadline,special,
    x.elected.map (Statute.plusDays 45),base,base*EmployeePlan.premiumPercent disabilityPremium⟩

structure ContinuationPlan where
  largestEmployerPriorTypical : Nat
  government : Bool := false
  church : Bool := false
  groupHealthOtherThanLongTermCare : Bool
  multiEmployer : Bool := false
  liableThirdPersonCausedBreach : Bool := false
  writtenAssumption : Bool := false
  validWrittenContinuationRequestToEquivalentProvider : Option Date := none
  coverage : ContinuationFacts
  provenBreach : Option BenefitBreach := none
  deriving Repr, ToJson, FromJson

structure ContinuationBill where
  planSubject : Bool
  coverage : ContinuationTerms
  assessment : Option BreachBill
  deriving Repr, DecidableEq, ToJson

def continuationBill (x : ContinuationPlan) : Option ContinuationBill := do
  let terms ← continuationTerms x.coverage
  let k := EmployeePlan.Violation.cobra x.largestEmployerPriorTypical (x.government || x.church)
  let yes := x.groupHealthOtherThanLongTermCare && !EmployeePlan.protectedPlan k
  let some f := x.provenBreach | return ⟨yes,terms,none⟩
  let person := x.liableThirdPersonCausedBreach
  let request := x.validWrittenContinuationRequestToEquivalentProvider
  guard (request.all Date.valid)
  let delay := if person && !x.writtenAssumption then request.map (Statute.plusDays 45) else none
  let payer := if person then PlanPayor.designatedThirdPerson else if x.multiEmployer then .plan else .employer
  let liable := yes && terms.qualifies && (!person || x.writtenAssumption || request.isSome)
  let bill ← benefitBill f k liable payer delay terms.lastPenaltyDate false none
  return ⟨yes,terms,some bill⟩

def spouseCOBRA : ContinuationPlan := {
  largestEmployerPriorTypical := 23,groupHealthOtherThanLongTermCare := true,provenBreach := some missedBenefit,
  coverage := {
    event := .jobOrHours,occurred := ⟨2025,1,10⟩,coverageLost := ⟨2025,2,1⟩,
    beneficiary := .spouse,coveredPreviousDayOrQualifyingChild := true,lossDueToEvent := true,
    employeeMedicareBeforeTermination := some ⟨2024,9,1⟩,premium := .insured 900,
    elected := some ⟨2025,3,10⟩,beneficiaryNotified := some ⟨2025,2,24⟩}}

def disabledLeave : ContinuationFacts :=
  {spouseCOBRA.coverage with
    beneficiary := .employee,employeeMedicareBeforeTermination := none,inspectCoverageMonth := 20,
    disability := some ⟨true,⟨2025,3,31⟩,⟨2025,4,1⟩,none,true,none⟩}

theorem medicare_extension_dates :
    (continuationTerms spouseCOBRA.coverage).map (fun t =>
      (t.termEnd,t.firstPaymentNotBefore,t.electionCannotEndBefore)) =
        some (some ⟨2027,9,1⟩,some ⟨2025,4,24⟩,⟨2025,4,25⟩) := by decide +kernel

/-- 26 CFR 54.4980B-8 Q&A-1. A second event after the original
    period preserves the disability premium through month 36. -/
def disabilityWithEvent (afterMonth18 : Bool) : ContinuationFacts :=
  {disabledLeave with
    beneficiary := .dependent,inspectCoverageMonth := 35,
    secondEvent := some (if afterMonth18 then ⟨2026,8,1⟩ else ⟨2026,6,1⟩)}

theorem late_event_keeps_higher_premium :
    (continuationTerms (disabilityWithEvent true)).map (·.maxPremiumCents) = some 135000 ∧
    (continuationTerms (disabilityWithEvent false)).map (·.maxPremiumCents) = some 91800 := by decide +kernel

theorem disability_month_price :
    (continuationTerms disabledLeave).map (fun t => (t.termEnd,t.maxPremiumCents)) =
      some (some ⟨2027,6,10⟩,135000) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
