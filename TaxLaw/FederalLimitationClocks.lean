import TaxLaw.MarketEntries
import TaxLaw.AssessmentPeriod
import TaxLaw.CollectionClock

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive AssessmentTarget where
  | income | personalHolding | estate | gift | excise | specialChapters | payroll | charity | retirement4973 | retirement4974 | employer4980H | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AssessmentException where
  | normal | termination | restitution | foundationContribution | foundationSetAside | carryLoss | carryCredit | carryForeign | election | partnershipJudgment | partnershipNotice | listedTransaction
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ReturnCapacity where
  | ordinary | substituted | trustOrPartner | exemptOrg | disc
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PromptRequest where
  | none | executor | proposedCompleted | underwayCompleted | dissolved
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SuspensionCause where
  | deficiency | groupDeficiency | courtCustody | absence | estateExtension | foreignExpropriation | seizure | bondDischarge | charity | bankruptcy | pfic | summons | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure SuspensionClaim where
  ground : SuspensionCause
  first : California.Date
  through : California.Date
  -- All partial-amount grounds relate to the entire assessed tranche.
  summonsIssued : Option California.Date := none
  attachedApprovalReasonsAndDesignation : Bool := false
  priorSummons : Bool := false
  relatedSummonsDate : Option California.Date := none
  enforced : Bool := false
  deriving Repr, ToJson, FromJson

def designatedSummons (t : SuspensionClaim) (baseline : California.Date) :=
  t.attachedApprovalReasonsAndDesignation && !t.priorSummons &&
    t.summonsIssued.any (fun d => d.valid && civilDay d+60 ≤ civilDay baseline &&
      t.relatedSummonsDate.all (fun r => r.valid && r.stamp ≥ d.stamp && civilDay r < civilDay d+30))
def suspensionApplies (t : SuspensionClaim) (collect : Bool) (baseline : California.Date) : Bool :=
  match t.ground with
  | .deficiency | .groupDeficiency | .charity | .bankruptcy | .other => true
  | .summons => !collect && designatedSummons t baseline
  | .absence => collect && (Procedure.months t.first 6).stamp ≤ (California.Statute.plusDays 1 t.through).stamp
  | _ => collect
def suspensionTail (t : SuspensionClaim) (collect : Bool) : Remedy.Stay :=
  let limitDay := match t.ground with
    | .deficiency | .groupDeficiency => California.Statute.plusDays 60 t.through
    | .courtCustody => Procedure.months t.through 6
    | .seizure | .bondDischarge => California.Statute.plusDays 30 t.through
    | .bankruptcy => (Remedy.taxBankruptcy collect t.first t.through).lastInclusiveWithStatutoryTail
    | .summons => California.Statute.plusDays (if t.enforced then 120 else 0) t.through
    | _ => t.through
  ⟨t.first,limitDay⟩
def suspensionFloor (t : SuspensionClaim) :=
  if t.ground == .absence then Procedure.months (California.Statute.plusDays 1 t.through) 6
  else if t.ground == .summons && !t.enforced then California.Statute.plusDays 60 t.through else t.first
/-- Union of the suspension intervals, including statutory tails.
    Floors bind the remaining running period at the close of the suspension. -/
def moveClock (began baseline : California.Date) (collect : Bool) (items : List SuspensionClaim) : Remedy.Clock :=
  let candidates := items.filter (fun x => suspensionApplies x collect baseline)
  let order := candidates.mergeSort (fun t u => t.first.stamp ≤ u.first.stamp)
  let orig := civilDay baseline
  let count := order.foldl (fun (acc : Remedy.Count) t =>
    if civilDay t.first > orig+acc.suspended then acc else
    let next := Remedy.extend orig acc (suspensionTail t collect)
    let hasFloor := t.ground == .absence || (t.ground == .summons && !t.enforced)
    let overlap := next.throughExclusive - (civilDay t.through + 1)
    if hasFloor && t.through.stamp ≥ began.stamp then
      { next with suspended := max next.suspended (civilDay (suspensionFloor t)+overlap-orig) }
    else next) ⟨civilDay began,0⟩
  ⟨began,baseline,count.suspended,California.Statute.plusDays count.suspended baseline⟩
structure LimitationFacts where
  exam : Remedy.Examination
  starts : California.Date
  yearEnding : Nat
  target : AssessmentTarget := .income
  capacity : ReturnCapacity := .ordinary
  qualifyingEntry : Bool := true
  willfulOtherThanAB : Bool := false
  undisclosedGift : Bool := false
  phcScheduleIncomplete : Bool := false
  noIndividualReturnRequired : Bool := false
  retirementBelowFMV : Bool := false
  error7701a52 : Bool := false
  prompt : PromptRequest := .none
  requestOn : Option California.Date := none
  special : AssessmentException := .normal
  referenceDate : Option California.Date := none
  adviserComplied : Option California.Date := none
  tentative6411 : Nat := 0
  amountsUnderHOrJ : Nat := 0
  admittedIncrementOnly : Bool := false
  assessmentOn : Option California.Date := none
  agreementEnd6502 : Option California.Date := none
  validPostTenYearReleaseEnd : Option California.Date := none
  civilCaseBegun : Option California.Date := none
  judgmentStillEnforceable : Bool := false
  seizureNotice : Option California.Date := none
  stays : List SuspensionClaim := []
  deriving Repr, ToJson, FromJson

def ordinaryIncomeClock (x : LimitationFacts) := x.target == .income || x.target == .personalHolding
def retirementClock (x : LimitationFacts) :=
  (x.target == .retirement4973 && !x.retirementBelowFMV) || x.target == .retirement4974
def assessmentAnchor (x : LimitationFacts) : Option California.Date :=
  let q := x.exam
  if x.target == .employer4980H || (retirementClock x && x.noIndividualReturnRequired) then
    some (if x.noIndividualReturnRequired && retirementClock x then q.due else Procedure.later q.due q.actual)
  else if x.capacity == .substituted || !x.qualifyingEntry then none
  else q.actual.map (Remedy.laterDate (if x.target == .payroll then ⟨x.yearEnding+1,4,15⟩ else q.due))
def sixYearRule (x : LimitationFacts) :=
  let m := x.exam.omission
  let personal := x.target == .personalHolding && x.phcScheduleIncomplete
  let nonIncome := [AssessmentTarget.gift,.estate,.specialChapters,.excise].contains x.target
  let excluded := if x.target == .excise then 0 else m.adequatelyDisclosedOther
  (ordinaryIncomeClock x && Remedy.years true m == 6) || personal ||
  (nonIncome && 4*(m.otherIncludibleOmitted-excluded) > m.grossShownBeforeBusinessCosts) ||
  (x.target == .retirement4973 && retirementClock x) || x.target == .employer4980H ||
  (x.error7701a52 && x.starts.stamp > 20250704)
def otherAssessmentEnd (x : LimitationFacts) : Option California.Date :=
  let first := match x.referenceDate,x.adviserComplied with
    | some a, some b => if a.stamp < b.stamp then some a else some b
    | some a, _ => some a
    | _, b => b
  match x.special with
  | .listedTransaction => first.map (fun d => Procedure.months d 12)
  | .carryLoss | .carryCredit => x.referenceDate
  | .carryForeign | .election | .partnershipJudgment | .foundationContribution =>
    x.referenceDate.map (fun d => Procedure.months d 12)
  | .foundationSetAside => x.referenceDate.map (fun d => Procedure.months d 24)
  | .partnershipNotice => x.referenceDate.map (fun d => Procedure.months (California.Statute.plusDays 90 d) 12)
  | _ => none
def limitWithoutStays (x : LimitationFacts) : Remedy.Expiry :=
  let q := x.exam
  if q.fraudWithIntent || x.willfulOtherThanAB || (x.undisclosedGift && x.target == .gift) ||
    x.special == .termination || x.special == .restitution then .noGeneralLimit else
  match assessmentAnchor x with
  | none => .noGeneralLimit
  | some anchor =>
    let long := sixYearRule x
    let regular := Procedure.months anchor (if long then 72 else 36)
    let rapid := x.prompt != .none && !long && x.target != .estate &&
      x.requestOn.any (fun d => q.actual.any (fun t => t.stamp ≤ d.stamp))
    let short := Procedure.months (x.requestOn.getD anchor) 18
    let base := if rapid && short.stamp < regular.stamp then short else regular
    let ext := Procedure.later base q.validWrittenGeneralAgreementThrough
    let special := otherAssessmentEnd x
    if special.isNone && x.special != .normal then .awaitsInformation else
    Remedy.foreignEnd (Procedure.later ext special) q.federalForeign
structure EnforcementDates where
  anchor : Option California.Date
  assessment : Remedy.Expiry
  admittedAdditional : Remedy.Expiry
  soleTentativeMaximum : Nat
  ordinaryCollection : Option Remedy.Clock
  timelySuitExtendsLevy : Bool
  nominalLevyInTime : Bool
  deriving Repr, DecidableEq, ToJson
def finiteLimit : Remedy.Expiry → Option California.Date
  | .finite d => some d
  | _ => none
def enforcementCalendar (x : LimitationFacts) : EnforcementDates :=
  let anchor := assessmentAnchor x
  let endAt := match limitWithoutStays x with
    | .finite z => Remedy.Expiry.finite (moveClock (anchor.getD z) z false x.stays).adjustedNominal
    | other => other
  let additional := Remedy.additional endAt (if ordinaryIncomeClock x then x.exam.extraSignedAdmissionCovered else none)
  let applicable := if x.admittedIncrementOnly then additional else endAt
  let accepted := x.assessmentOn.filter (fun t => (finiteLimit applicable).all (fun d => t.stamp ≤ d.stamp))
  let collected := accepted.map (fun d =>
    let ordinary := Procedure.months d 120
    let extended := Procedure.later ordinary (x.agreementEnd6502.map (California.Statute.plusDays 89))
    moveClock d (Procedure.later extended x.validPostTenYearReleaseEnd) true x.stays)
  let valid (d : California.Date) :=
    collected.any (fun c => c.began.stamp ≤ d.stamp && d.stamp ≤ c.adjustedNominal.stamp)
  let extended := x.judgmentStillEnforceable && x.civilCaseBegun.any valid
  let levy := x.seizureNotice.any (fun d => valid d ||
    (extended && x.civilCaseBegun.any (fun t => t.stamp ≤ d.stamp)))
  ⟨anchor,endAt,additional,x.tentative6411-x.amountsUnderHOrJ,collected,extended,levy⟩
def examineEnforcement (x : LimitationFacts) : Option EnforcementDates := do
  guard (x.starts.valid && x.exam.due.valid && x.exam.actual.all California.Date.valid &&
    [x.referenceDate,x.adviserComplied,x.assessmentOn,x.requestOn,x.agreementEnd6502,
     x.exam.validWrittenGeneralAgreementThrough,x.exam.extraSignedAdmissionCovered,x.validPostTenYearReleaseEnd,
     x.civilCaseBegun,x.seizureNotice].all (fun t => t.all California.Date.valid) &&
    x.stays.all (fun s => s.first.valid && s.through.valid && s.first.stamp ≤ s.through.stamp))
  return enforcementCalendar x
def limitedAssessment : LimitationFacts :=
  {exam := (Remedy.quarterOmitted 0 0 false).irs, starts := ⟨2025,1,1⟩, yearEnding := 2025,
   assessmentOn := some ⟨2028,4,15⟩, stays := [{ground := .bankruptcy,first := ⟨2028,4,20⟩,through := ⟨2028,4,25⟩}]}
theorem content_error_new_year :
    sixYearRule {limitedAssessment with error7701a52 := true, starts := ⟨2025,7,4⟩} = false ∧
    sixYearRule {limitedAssessment with error7701a52 := true, starts := ⟨2025,7,5⟩} = true :=
  by decide +kernel
theorem listed_earlier_disclosure_controls :
    otherAssessmentEnd {limitedAssessment with
      special := .listedTransaction, referenceDate := some ⟨2030,7,1⟩, adviserComplied := some ⟨2030,6,30⟩} =
      some ⟨2031,6,30⟩ := by decide +kernel

def yearsToAssessRows (x : LimitationFacts) : TradeRows :=
  let v := enforcementCalendar x
  let q := x.exam
  let m := q.omission
  let inc := ordinaryIncomeClock x
  let t := x.target
  let a := x.special
  let date (z : Option California.Date) := dateIf z.isSome (z.getD x.starts)
  let ok (b : Bool) := traceIf b "Applicable condition"
  let effect (b : Bool) := match v.assessment with | .finite d => dateIf b d | .awaitsInformation => checkIf b "Information date pending" | .noGeneralLimit => traceIf b "No general assessment limit"
  let special (w : AssessmentException) := effect (a == w)
  let foreign := match q.federalForeign with | .noFailure => false | _ => true

  List.flatten
    [[[effect true],
      [date v.anchor],
      [date v.anchor],
      [traceIf (x.capacity == .substituted) "Secretary return does not start clock"],
      [ok (x.qualifyingEntry && (t == .excise || t == .specialChapters))],
      [ok q.fraudWithIntent],
      [ok x.willfulOtherThanAB],
      [ok v.anchor.isNone],
      [date q.validWrittenGeneralAgreementThrough],
      [traceIf q.validWrittenGeneralAgreementThrough.isSome "Notify of right to decline or limit"],
      [checkIf true "Agreement special rules"],
      [special .termination],
      [date (finiteLimit v.admittedAdditional)],
      [effect foreign],
      [effect foreign],
      [ok (x.undisclosedGift && t == .gift)]],
     List.replicate 3 [special .listedTransaction],
     [[special .restitution],
      [effect (a == .partnershipJudgment || a == .partnershipNotice)],
      [special .partnershipJudgment],
      [special .partnershipNotice],
      [effect (x.prompt != .none && t != .estate)],
      [ok (x.prompt == .proposedCompleted)],
      [ok (x.prompt == .underwayCompleted)],
      [ok (x.prompt == .dissolved)]],
     List.replicate 3 [effect (inc && sixYearRule x)],
     [[ok (inc && 4*Remedy.omission m > m.grossShownBeforeBusinessCosts)]],
     List.replicate 3 [ok (inc && m.countableForeignAssetPart > 5000)],
     [[effect (inc && sixYearRule x)],
      [effect (inc && sixYearRule x)],
      [valueIf inc m.grossShownBeforeBusinessCosts],
      [valueIf inc m.grossUnderstatedForBasis],
      [valueIf inc m.adequatelyDisclosedOther],
      [effect (inc && m.other951aOmission)],
      [effect (t == .estate || t == .gift)],
      [effect (t == .excise || t == .specialChapters)]],
     List.replicate 4 [effect (t == .personalHolding && x.phcScheduleIncomplete)],
     [[ok (x.capacity == .trustOrPartner)],
      [ok (x.capacity == .exemptOrg)],
      [ok (x.capacity == .disc)],
      [special .carryLoss],
      [special .carryForeign],
      [special .carryCredit],
      [special .carryCredit],
      [valueIf (x.tentative6411 > 0) v.soleTentativeMaximum],
      [effect (t == .charity)],
      [special .foundationContribution],
      [special .foundationSetAside],
      [effect (retirementClock x)]],
     List.replicate 3 [effect (retirementClock x && x.noIndividualReturnRequired)],
     [[effect (t == .retirement4973 && retirementClock x)],
      [ok x.retirementBelowFMV],
      [special .election],
      [effect (t == .employer4980H)],
      [effect (x.error7701a52 && x.starts.stamp > 20250704)],
      [checkIf true "6013(b)(3) and (4)"]]]

def levyAfterAssessmentRows (x : LimitationFacts) : TradeRows :=
  let v := enforcementCalendar x
  let date (z : Option California.Date) := dateIf z.isSome (z.getD x.starts)
  let ok (b : Bool) := traceIf b "Applicable condition"

  [[ok v.nominalLevyInTime],
   [date (v.ordinaryCollection.map (·.adjustedNominal))],
   [ok (x.agreementEnd6502.isSome || x.validPostTenYearReleaseEnd.isSome)],
   [date (x.agreementEnd6502.map (California.Statute.plusDays 90))],
   [date x.validPostTenYearReleaseEnd],
   [traceIf v.timelySuitExtendsLevy "Extended while unsatisfied and enforceable"],
   [date x.seizureNotice]]

def collectionTollingRows (x : LimitationFacts) : TradeRows :=
  let q := x.exam
  let ok (b : Bool) := traceIf b "Applicable condition"
  let base := (finiteLimit (limitWithoutStays x)).getD q.due
  let stay (why : SuspensionCause) := ok (x.stays.any (fun s => s.ground == why && (suspensionApplies s false base || suspensionApplies s true base)))
  let issued := x.stays.filter (fun s => s.ground == .summons && designatedSummons s base)

  List.flatten
    [[[stay .deficiency],
      [stay .groupDeficiency],
      [stay .courtCustody],
      [stay .absence],
      [stay .estateExtension],
      [stay .foreignExpropriation],
      [stay .seizure]],
     List.replicate 4 [stay .bondDischarge],
     [[stay .charity]],
     List.replicate 3 [stay .bankruptcy],
     [[stay .pfic]],
     List.replicate 4 [stay .summons],
     [[countIf (issued.any (·.enforced)) 120],
      [countIf (issued.any (!·.enforced)) 60]],
     List.replicate 7 [ok (!issued.isEmpty)],
     [[ok (x.stays.any (·.priorSummons))]],
     List.replicate 4 [checkIf (!issued.isEmpty) "Judicial enforcement period and prior reasonable requests"],
     [[checkIf true "Special suspensions"],
      [checkIf true "547(f)"],
      [checkIf true "subchapter B of chapter 70"],
      [checkIf true "chapter 71"],
      [checkIf true "6694(c)(3)"],
      [checkIf true "860(h)"]]]

def assessmentCrossSectionsRows (x : LimitationFacts) : TradeRows :=
  let v := enforcementCalendar x
  let date (z : Option California.Date) := dateIf z.isSome (z.getD x.starts)

  [[date (finiteLimit v.assessment)],
   [checkIf true "905(c)"],
   [checkIf true "63(e)(3)"],
   [checkIf true "1033(a)(2)(C) and (D)"],
   [checkIf true "2204"],
   [checkIf true "7507"],
   [checkIf true "7508"],
   [checkIf true "chapter 71"],
   [checkIf true "6206"],
   [checkIf true "6601(g)"],
   [checkIf true "6696(d)(1)"]]

def assessmentClocksCalcRule (k : String) (x : LimitationFacts) : Option (Resolution EnforcementDates) := do
  guard (["US:6501","US:6502","US:6503","US:6504"].contains k)
  let r ← examineEnforcement x
  return .onlyWhen true r r

theorem assessmentClocksCalc_exact (k : String) (x : LimitationFacts) (r : EnforcementDates) :
    resolve (assessmentClocksCalcRule k) x = some r ↔ permits (assessmentClocksCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AssessmentClocksQuestion where
  | yearsToAssess (facts : LimitationFacts)
  | levyAfterAssessment (facts : LimitationFacts)
  | collectionTolling (facts : LimitationFacts)
  | assessmentCrossSections (facts : LimitationFacts)
  deriving Repr, ToJson, FromJson

def assessmentClocksPlan : AssessmentClocksQuestion → Plan TradeEffect
  | .yearsToAssess x => ⟨"US:6501",yearsToAssessRows x⟩
  | .levyAfterAssessment x => ⟨"US:6502",levyAfterAssessmentRows x⟩
  | .collectionTolling x => ⟨"US:6503",collectionTollingRows x⟩
  | .assessmentCrossSections x => ⟨"US:6504",assessmentCrossSectionsRows x⟩

abbrev assessmentClocksRule := readPlan assessmentClocksPlan
theorem assessmentClocks_cases (k : String) (x : AssessmentClocksQuestion) (v : Judgments TradeEffect) :
    resolve (assessmentClocksRule k) x = some v ↔ permits (assessmentClocksRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
