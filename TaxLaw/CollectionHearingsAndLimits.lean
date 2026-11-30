import TaxLaw.MarketEntries
import TaxLaw.CollectionNotice

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
inductive NoticeService where
  | person | dwelling | mail | invalid
  deriving Repr, DecidableEq, ToJson, FromJson

inductive LevyException where
  | none | stateRefund | employment | contractor
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DefenseAtHearing where
  | liability | spouse | appropriateness | alternative | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive NegotiationPhase where
  | none | offerPending | offerRejected | planPending | planRejected | effectivePlan | terminated
  deriving Repr, DecidableEq, ToJson, FromJson

inductive LevySubject where
  | otherAsset | necessity | household | books | unemployment | mail | railroad | pension | workersComp | earnedIncome | veteran11 | veteranOther | publicNational | publicLocal | training | federalPayment | vendor | medicareProvider
  deriving Repr, DecidableEq, ToJson, FromJson

structure LevyHearing where
  process : TraderRights.ProcessNotice
  service : NoticeService := .mail
  lienFiled : Option Date := none
  requested : Option Date := none
  writtenGrounds : Bool := false
  closed : List Date := []
  debt : Nat := 0
  special : LevyException := .none
  topic : DefenseAtHearing := .other
  noticeReceived : Bool := false
  priorOpportunity : Bool := false
  priorIssue : Bool := false
  participated : Bool := false
  frivolous : Bool := false
  finalPartnership : Bool := false
  changedFactsAfterExhaustion : Bool := false
  determination : Option Date := none
  daysBankruptcy : Nat := 0
  petition : Option Date := none
  deriving Repr,ToJson,FromJson
def fifthLienDay (x : LevyHearing) :=
  x.lienFiled.bind fun d => TraderRights.businessAfter d 5 x.closed
def opensLevyHearing (x : LevyHearing) (lien : Bool) :=
  if lien then fifthLienDay x else x.process.properPriorNotice
def hearingLast (x : LevyHearing) (lien : Bool) :=
  (opensLevyHearing x lien).bind fun d => Returns.following (plusDays 30 d) x.closed
def hearingTimely (x : LevyHearing) (lien : Bool) :=
  x.writtenGrounds && !x.process.usedEarlierPeriodReview && x.requested.any (fun d =>
     d.valid && (opensLevyHearing x lien).any (fun t => d.stamp > t.stamp) &&
       (hearingLast x lien).any (fun last => d.stamp ≤ last.stamp))
def lienInitialNotice (x : LevyHearing) : Bool :=
  x.service != .invalid && x.lienFiled.any (fun filed =>
    x.process.properPriorNotice.any (fun d =>
      (DueProcess.lienDates true filed d (x.requested.getD d) x.closed false false false).any (·.1)))
def permittedDefense (x : LevyHearing) (lien : Bool) :=
  !(x.topic == .liability && (x.noticeReceived || x.priorOpportunity)) &&
    ((!lien && x.changedFactsAfterExhaustion) ||
       !(x.frivolous || x.finalPartnership || (x.priorIssue && x.participated)))
def levyAppealDeadline (x : LevyHearing) :=
  x.determination.bind (fun d =>
    Returns.following (plusDays (if x.daysBankruptcy > 0 then 60+x.daysBankruptcy else 30) d) x.closed)
def procedureForCDP (x : LevyHearing) (lien : Bool) : TraderRights.ProcessNotice :=
  {x.process with
   federal := true
   jeopardy := !lien && x.process.jeopardy
   properPriorNotice := if x.service == .invalid then none else x.process.properPriorNotice
   specifiedUSRefundEmploymentOrContractorLevy := !lien && x.special != .none
   qualifyingReviewRequestedInTime := hearingTimely x lien}
def hearingRights (x : LevyHearing) (lien : Bool) :=
  let b := TraderRights.treatment (procedureForCDP x lien)
  if lien then {b with satisfiesPreliminaryRule := lienInitialNotice x} else b
def hearingSample : LevyHearing :=
  {process := TraderRights.reviewed true true,lienFiled := some ⟨2025,6,2⟩, debt := 25000,
   requested := some ⟨2025,6,16⟩,writtenGrounds := true,topic := .liability}

structure LevyFinancials where
  subject : LevySubject
  valueCents : Nat
  previousCents : Nat := 0
  otherIncomeCents : Nat := 0
  orderedSupportCents : Nat := 0
  verifiedStatement : Bool := false
  annualStandard : Nat := 0
  dependents : Nat := 0
  periodsPerYear : Nat := 52
  approvedContinuous : Bool := false
  meansTested : Bool := false
  certified6305 : Bool := false
  supportGarnishedCents : Nat := 0
  deriving Repr,ToJson,FromJson
structure LevyExecution where
  tests : DueProcess.Orders
  money : LevyFinancials
  demand : Date
  collectionDate : Date
  intent : Option Date
  hearing : Option LevyHearing := none
  intentService : NoticeService := .mail
  summoned : Bool := false
  forSale : Bool := false
  unpaid : Bool := true
  divisiblePayroll : Bool := false
  trustPenalty : Bool := false
  pendingSuit : Bool := false
  bindingDecision : Bool := false
  estoppel : Bool := false
  waiver : Bool := false
  priorLevy : Bool := false
  authorizedOffset : Bool := false
  counterclaimOrRelated : Bool := false
  phase : NegotiationPhase := .none
  rejectionOrTermination : Option Date := none
  appealPendingTimely : Bool := false
  deriving Repr,ToJson,FromJson
def protectedIncomeBase (x : LevyFinancials) :=
  if x.verifiedStatement then x.annualStandard + 5100*x.dependents else 15750
def personalLevyAllowance (x : LevyFinancials) :=
  DueProcess.toCent (protectedIncomeBase x*100) x.periodsPerYear - x.otherIncomeCents
def deductibleSupport (x : LevyFinancials) :=
  if x.certified6305 then x.supportGarnishedCents else x.orderedSupportCents
def specifiedLevy (x : LevyFinancials) :=
  x.approvedContinuous &&
    ([LevySubject.vendor,.medicareProvider,.railroad,.unemployment,.workersComp,.earnedIncome,
       .publicNational,.publicLocal].contains x.subject ||
       (x.subject == .federalPayment && !x.meansTested))
def maximumLevyPercent (x : LevyFinancials) : Nat :=
  if x.subject == .vendor || x.subject == .medicareProvider then 100 else 15
def exemptFromLevy (x : LevyFinancials) : Nat :=
  if specifiedLevy x then 0 else
    min x.valueCents (match x.subject with
    | .household => 1171000-x.previousCents
    | .books => 586000-x.previousCents
    | .earnedIncome => deductibleSupport x + personalLevyAllowance x
    | .unemployment | .railroad | .pension =>
      if x.certified6305 then deductibleSupport x + personalLevyAllowance x else x.valueCents
    | .vendor | .medicareProvider | .federalPayment | .otherAsset => 0
    | _ => x.valueCents)
def continuousCeiling (x : LevyFinancials) :=
  if specifiedLevy x then x.valueCents*maximumLevyPercent x/100
    else x.valueCents-exemptFromLevy x
def levyOrder (x : LevyExecution) : DueProcess.Orders :=
  match x.hearing with
  | none => x.tests
  | some h => {x.tests with us := {x.tests.us with procedure := procedureForCDP h false}}
def possibleJeopardy (x : LevyExecution) := (levyOrder x).us.procedure.jeopardy
def validIntent (x : LevyExecution) :=
  possibleJeopardy x || (x.intentService != .invalid && x.intent.any (fun d =>
    d.valid && (plusDays 30 d).stamp ≤ x.collectionDate.stamp))
def collectionException (x : LevyExecution) :=
  x.waiver || possibleJeopardy x || x.priorLevy || x.authorizedOffset
def protectedSuit (x : LevyExecution) :=
  !collectionException x && (x.divisiblePayroll || x.trustPenalty) && x.pendingSuit &&
    (x.bindingDecision || x.estoppel)
def protectedArrangement (x : LevyExecution) : Bool :=
  !collectionException x && match x.phase with
  | .none => false
  | .offerPending | .planPending | .effectivePlan => true
  | _ => x.appealPendingTimely || x.rejectionOrTermination.any (fun t =>
      t.stamp ≤ x.collectionDate.stamp && x.collectionDate.stamp ≤ (plusDays 30 t).stamp)
def levyCollectionToll (x : LevyExecution) :=
  protectedSuit x || (protectedArrangement x && x.phase != .effectivePlan)
def propertyRestrictions (x : LevyExecution) :=
  let s := levyOrder x
  let r := DueProcess.levyTests true s.asset s.us
  r.smallHomeProtected || !r.officerOrJeopardyTestPassed ||
    (r.courtNeededForLevy && !s.us.writtenJudicialAuthorizationAtRelevantStage)
def canSeize (x : LevyExecution) :=
  let q := levyOrder x
  let b := DueProcess.levyTests true q.asset q.us
  x.money.periodsPerYear > 0 && x.collectionDate.valid2025 && x.demand.valid &&
    x.demand.stamp ≤ x.collectionDate.stamp && q.us.procedure.federal &&
    q.us.procedure.firstLevy.stamp ≤ x.collectionDate.stamp && x.unpaid &&
    (possibleJeopardy x || (!x.summoned && (plusDays 10 x.demand).stamp < x.collectionDate.stamp)) &&
    validIntent x && b.processRulePassed && (!x.forSale || b.investigationSatisfied) &&
    !b.costsExceedComparisonAmount && !propertyRestrictions x &&
    !protectedSuit x && !protectedArrangement x
def availableLevy (x : LevyExecution) :=
  if canSeize x then min (100*x.tests.us.amountOfLevy) (continuousCeiling x.money) else 0
def weeklyLevy : LevyExecution :=
  {tests := DueProcess.orders .otherAsset 8100 false false false,
   money := {subject := .earnedIncome,valueCents := 100000, verifiedStatement := true, annualStandard := 15750},
   demand := ⟨2025,3,5⟩,collectionDate := ⟨2025,9,10⟩,intent := some ⟨2025,5,12⟩}
inductive LevyRightsAndLimits where
  | access (rights : TraderRights.Rights) (hearBy : Option Date) (issueMayProceed : Bool)
      (petitionBy : Option Date) (petitionTimely : Option Bool)
  | limit (stateAndFederal : Option DueProcess.Bars) (procedureAllows : Bool) (exemptCents ceilingCents : Nat)
      (limitationsSuspendedHere : Bool)
  deriving Repr,DecidableEq,ToJson
def hearingEffect (x : LevyHearing) (lien : Bool) :=
  let d := levyAppealDeadline x
  LevyRightsAndLimits.access (hearingRights x lien) (hearingLast x lien) (permittedDefense x lien)
    d (d.bind fun t => x.petition.map fun k =>
      k.valid && k.stamp ≤ t.stamp && x.determination.any (fun z => z.stamp ≤ k.stamp))
def seizeEffect (x : LevyExecution) :=
  LevyRightsAndLimits.limit (DueProcess.protect (levyOrder x)).toOption (canSeize x)
    (if propertyRestrictions x then x.money.valueCents else exemptFromLevy x.money)
    (availableLevy x) (levyCollectionToll x)

def lienReviewValue (x : LevyHearing) : LevyRightsAndLimits :=
  hearingEffect x true

def hearingLevyValue (x : LevyHearing) : LevyRightsAndLimits :=
  hearingEffect x false

def levyMaximumValue (x : LevyExecution) : LevyRightsAndLimits :=
  seizeEffect x

def exemptionLevyValue (x : LevyExecution) : LevyRightsAndLimits :=
  seizeEffect x

theorem pending_plan_holds_limitations :
    levyCollectionToll {weeklyLevy with phase := .planPending} ∧
    !levyCollectionToll {weeklyLevy with phase := .effectivePlan} ∧
    protectedArrangement {weeklyLevy with phase := .effectivePlan} := by decide +kernel
theorem levy_dependent_changes_weekly_limit :
    availableLevy weeklyLevy = 69712 ∧
    availableLevy {weeklyLevy with money := {weeklyLevy.money with dependents := 1}} = 59904 := by decide +kernel
theorem continuous_vendor_ceiling :
    continuousCeiling {subject := .vendor, valueCents := 100000, approvedContinuous := true} = 100000 ∧
    continuousCeiling {subject := .railroad, valueCents := 100000, approvedContinuous := true} = 15000 :=
    by decide +kernel
def lienReviewRows (x : LevyHearing) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let b := hearingRights x true
  let t := b.ordinaryRequestedReview
  let issue := t && permittedDefense x true
  let s := b.satisfiesPreliminaryRule && !b.reasonablePostLevyOpportunityInstead

  List.flatten
    [[[ok s],
      [ok s],
      [ok (s && x.service == .person)],
      [ok (s && x.service == .dwelling)],
      [ok (s && x.service == .mail)],
      [day (fifthLienDay x)],
      [ok s],
      [val s x.debt],
      [day (hearingLast x true)]],
     List.replicate 3 [ok s],
     [[ok t],
      [ok x.process.usedEarlierPeriodReview],
      [ok (t && b.reviewerPasses)],
      [checkIf t "Coordinate 6330 hearing"],
      [ok issue, day (levyAppealDeadline x)]]]

def hearingLevyRows (x : LevyHearing) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let b := hearingRights x false
  let t := b.ordinaryRequestedReview
  let issue := t && permittedDefense x false
  let s := b.satisfiesPreliminaryRule && !b.reasonablePostLevyOpportunityInstead
  let z := b.reasonablePostLevyOpportunityInstead

  List.flatten
    [[[ok s],
      [ok s],
      [ok (s && x.service == .person)],
      [ok (s && x.service == .dwelling)],
      [ok (s && x.service == .mail)],
      [ok s],
      [ok s],
      [val s x.debt],
      [day (hearingLast x false)]],
     List.replicate 6 [ok s],
     [[ok t],
      [ok x.process.usedEarlierPeriodReview],
      [ok (t && b.reviewerPasses)],
      [ok t],
      [ok t],
      [ok issue],
      [ok (issue && x.topic == .spouse)],
      [ok (issue && x.topic == .appropriateness)],
      [ok (issue && x.topic == .alternative)],
      [ok (issue && x.topic == .liability)]],
     List.replicate 4 [checkIf t "Verification, issues raised and balance"],
     [[ok (t && !issue)],
      [ok (t && x.priorIssue)],
      [ok (t && x.participated)],
      [ok x.frivolous],
      [ok x.finalPartnership],
      [ok x.changedFactsAfterExhaustion],
      [day (levyAppealDeadline x)],
      [countIf (x.daysBankruptcy > 0) (x.daysBankruptcy+30)],
      [ok x.determination.isSome],
      [ok x.determination.isSome],
      [ok (x.determination.isSome && x.changedFactsAfterExhaustion)],
      [ok b.levySuspendedHere, day b.earliestRelevantPeriodCanExpire],
      [ok (t && x.process.pendingUSAppeal && x.process.courtGoodCauseAndLiabilityNotAtIssue)],
      [ok z],
      [ok (z && x.process.jeopardy)],
      [ok (z && x.special == .stateRefund)],
      [ok (z && x.special == .employment)],
      [ok (z && x.special == .contractor)],
      [ok z],
      [ok x.frivolous],
      [ok (x.special != .none)],
      [ok (z && x.special == .employment)],
      [ok (z && x.special == .contractor)]]]

def levyMaximumRows (x : LevyExecution) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := levyOrder x
  let s := a.us
  let b := DueProcess.levyTests true a.asset s
  let m := x.money
  let n := m.subject
  let u := specifiedLevy m
  let w := n == .earnedIncome
  let o := protectedSuit x || protectedArrangement x
  let f (k : NegotiationPhase) := ok (protectedArrangement x && x.phase == k)

  List.flatten
    [[[pay (canSeize x) (availableLevy x)],
      [pay (canSeize x) (availableLevy x)],
      [ok x.priorLevy],
      [ok (validIntent x)],
      [ok (validIntent x)],
      [ok (x.intentService == .person)],
      [ok (x.intentService == .dwelling)],
      [ok (x.intentService == .mail)],
      [day (x.intent.map (plusDays 30))],
      [ok (possibleJeopardy x)]],
     List.replicate 8 [ok (x.intent.isSome && x.intentService != .invalid)],
     [[ok (w && canSeize x)],
      [val b.costsExceedComparisonAmount s.costsOfSale],
      [ok (x.summoned && !possibleJeopardy x)],
      [ok (possibleJeopardy x)],
      [pay u (continuousCeiling m)],
      [ok u],
      [ok (u && n == .federalPayment)],
      [ok (u && [LevySubject.unemployment,.workersComp,.earnedIncome,.publicNational,.publicLocal].contains n)],
      [ok (u && n == .railroad)],
      [pay (u && (n == .vendor || n == .medicareProvider)) (continuousCeiling m)],
      [ok (protectedSuit x)],
      [ok (x.pendingSuit && x.bindingDecision)],
      [ok (x.pendingSuit && x.estoppel)],
      [ok (x.divisiblePayroll || x.trustPenalty)],
      [ok x.divisiblePayroll],
      [ok x.trustPenalty],
      [ok (collectionException x)],
      [ok x.waiver],
      [ok (possibleJeopardy x)],
      [ok (collectionException x)],
      [ok x.authorizedOffset],
      [ok x.priorLevy],
      [ok (o && !x.counterclaimOrRelated)],
      [ok (o && x.counterclaimOrRelated)],
      [ok (o && x.counterclaimOrRelated)],
      [ok o],
      [ok (levyCollectionToll x)],
      [ok x.pendingSuit],
      [ok (x.forSale && b.investigationSatisfied)],
      [ok (x.forSale && b.investigationSatisfied)],
      [ok (x.forSale && s.liabilityVerified)],
      [ok (x.forSale && s.costAnalysisCompleted)],
      [ok (x.forSale && s.equityEnoughAfterExpenses)],
      [ok (x.forSale && s.alternativesInvestigated)],
      [ok (protectedArrangement x && (x.phase == .offerPending || x.phase == .offerRejected))],
      [f .offerPending],
      [f .offerRejected],
      [f .offerPending],
      [ok (protectedArrangement x && x.phase != .offerPending && x.phase != .offerRejected)],
      [f .planPending],
      [f .planRejected],
      [f .effectivePlan],
      [f .terminated],
      [ok (collectionException x)],
      [ok (collectionException x)],
      [ok (protectedArrangement x && levyCollectionToll x)],
      [ok (collectionException x)],
      [checkIf (possibleJeopardy x) "Jeopardy"],
      [checkIf x.forSale "6335"],
      [checkIf x.unpaid "6343"]]]

def exemptionLevyRows (x : LevyExecution) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := levyOrder x
  let s := a.us
  let b := DueProcess.levyTests true a.asset s
  let m := x.money
  let n := m.subject
  let u := specifiedLevy m
  let w := n == .earnedIncome
  let d := exemptFromLevy m
  let r (k : LevySubject) := pay (n == k) d

  List.flatten
    [[[pay true (if propertyRestrictions x then m.valueCents else d)],
      [r .necessity],
      [r .household],
      [r .books],
      [r .unemployment],
      [r .mail],
      [pay (n == .railroad || n == .pension) d],
      [r .workersComp],
      [pay (w && !m.certified6305) (deductibleSupport m)],
      [r .earnedIncome],
      [pay (n == .veteran11 || n == .veteranOther) d],
      [r .veteran11],
      [r .veteranOther],
      [pay (n == .publicNational || n == .publicLocal) d],
      [r .publicNational],
      [r .publicLocal],
      [r .training],
      [val b.smallHomeProtected s.amountOfLevy],
      [ok (b.smallHomeProtected && a.asset != .residentialOther)],
      [ok (b.smallHomeProtected && a.asset == .residentialOther)],
      [ok (propertyRestrictions x)],
      [ok (a.asset == .principal)],
      [ok (a.asset == .businessOnly)],
      [pay (n == .household || n == .books) d],
      [pay true d],
      [pay (w && m.periodsPerYear == 52) (personalLevyAllowance m)]],
     List.replicate 6 [traceIf false "151 exemption amount is zero in 2025"],
     [[pay (w && m.periodsPerYear != 52) (personalLevyAllowance m)],
      [val w (protectedIncomeBase m)],
      [val w (protectedIncomeBase m)],
      [countIf (w && m.periodsPerYear == 52) 52],
      [val (w && m.verifiedStatement) (5100*m.dependents)]],
     List.replicate 4 [val w 5100],
     [[val (w && !m.verifiedStatement) 15750],
      [ok (b.courtNeededForLevy && s.writtenJudicialAuthorizationAtRelevantStage)],
      [ok (b.courtNeededForLevy && s.writtenJudicialAuthorizationAtRelevantStage)],
      [ok (a.asset == .businessOnly && b.officerOrJeopardyTestPassed)],
      [ok (a.asset == .businessOnly && s.businessApprovalBySpecifiedOfficerAndOtherAssetsInadequate)],
      [ok (a.asset == .businessOnly && possibleJeopardy x)],
      [ok (a.asset == .businessOnly && s.businessApprovalBySpecifiedOfficerAndOtherAssetsInadequate)],
      [pay u (continuousCeiling m)]],
     List.replicate 4 [val (n == .household) 11710, val (n == .books) 5860]]

inductive IncomeAndLeviesQuestion where
  | lienReview (facts : LevyHearing)
  | hearingLevy (facts : LevyHearing)
  | levyMaximum (facts : LevyExecution)
  | exemptionLevy (facts : LevyExecution)
  deriving Repr, ToJson, FromJson

def incomeAndLeviesPlan : IncomeAndLeviesQuestion → Plan TradeEffect
  | .lienReview x => ⟨"US:6320",lienReviewRows x⟩
  | .hearingLevy x => ⟨"US:6330",hearingLevyRows x⟩
  | .levyMaximum x => ⟨"US:6331",levyMaximumRows x⟩
  | .exemptionLevy x => ⟨"US:6334",exemptionLevyRows x⟩

abbrev incomeAndLeviesRule := readPlan incomeAndLeviesPlan
theorem incomeAndLevies_cases (k : String) (x : IncomeAndLeviesQuestion) (v : Judgments TradeEffect) :
    resolve (incomeAndLeviesRule k) x = some v ↔ permits (incomeAndLeviesRule k) x v :=
  prescribed_effect _ _ _

def incomeAndLeviesAnswer (x : IncomeAndLeviesQuestion) :=
  some (match x with
    | .lienReview q => lienReviewValue q
    | .hearingLevy q => hearingLevyValue q
    | .levyMaximum q => levyMaximumValue q
    | .exemptionLevy q => exemptionLevyValue q)

def incomeAndLeviesCalcRule (k : String) (x : IncomeAndLeviesQuestion) : Option (Resolution LevyRightsAndLimits) := do
  let ok : Bool := match x with
    | .lienReview _ => k == "US:6320"
    | .hearingLevy _ => k == "US:6330"
    | .levyMaximum _ => k == "US:6331"
    | .exemptionLevy _ => k == "US:6334"
  guard ok
  let r ← incomeAndLeviesAnswer x
  return .onlyWhen true r r

theorem incomeAndLeviesCalc_exact (k : String) (x : IncomeAndLeviesQuestion) (r : LevyRightsAndLimits) :
    resolve (incomeAndLeviesCalcRule k) x = some r ↔ permits (incomeAndLeviesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
