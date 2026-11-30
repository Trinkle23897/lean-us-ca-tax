import TaxLaw.MarketEntries
import TaxLaw.PaymentChoices
import TaxLaw.UnemploymentContributions
import TaxLaw.CorporateForeignRecovery

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
open Procedure (months)
inductive DemandType where
  | ordinary | receivership | jeopardy | deficiency
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PlanIssue where
  | none | jeopardy | misleading | finances | installmentMissed | otherOverdue | noUpdate
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExtensionSource where
  | returnShown | deficiency | estateTax | finalInstallment | unpaidClaim | remainder
  deriving Repr, DecidableEq, ToJson, FromJson
structure DemandDates where
  kind : DemandType
  due : Date
  received : Bool
  restricted : Bool
  tax : Nat
  interest : Nat
  additions : Nat
  penalties : Nat
  deriving Repr, ToJson, FromJson

structure UIQuarter where
  quarter : Nat
  firstEmployerQuarter : Nat
  periodTaxableWages : Nat
  priorUnpaidCents : Nat
  otherNetTaxCents : Nat
  priorYear : Bool
  closed : List Date
  annual : Option FUTAReturn
  deriving Repr, ToJson, FromJson

structure PaymentSchedule where
  terms : Additions.ChoosePlan
  start : Date
  event : Date
  issue : PlanIssue
  reasonedNotice : Option Date
  agreement : Bool
  partialCollection : Bool
  debit : Bool
  declinesBecauseUnable : Bool
  completed : Bool
  rejection : Bool
  agi : Nat
  poverty : Nat
  fee : Nat
  originalCap : Nat
  deriving Repr, ToJson, FromJson

structure DeferredBill where
  source : ExtensionSource
  due : Date
  amount : Nat
  chapter : Nat
  hardship : Bool
  reasonable : Bool
  exceptional : Bool
  neglect : Bool
  abroad : Bool
  remainderElection : Bool
  lastInstallment : Option Date
  precedentEnd : Option Date
  deriving Repr, ToJson, FromJson

structure CarrybackBill where
  lossReturnDeadline : Date
  tentative : Option Date
  notice : Option Date
  yearStart : Nat
  estimate : Nat
  returnTax : Nat
  assessments : Nat
  paid : Nat
  reduction : Nat
  errorAmount : Nat
  previouslyDeferred : Nat
  proper : Bool
  consolidated : Bool
  approvedConsolidation : Bool
  jeopardy : Bool
  receipt : Bool
  deriving Repr, ToJson, FromJson

structure RecoveryDelay where
  property : RestoredProperty
  election : Bool
  hardship : Bool
  propertySold : Bool
  laterProperty : Bool
  defaulted : Bool
  incrementalGainTax : Nat
  previouslyRecoveredNetMoney : Nat
  netSaleMoney : Nat
  paidEarly : Nat
  taxPaid : Nat
  deficiency : Nat
  firstDayNextTaxYear : Date
  regularDue : Date
  deriving Repr, ToJson, FromJson

def demandTotal (x : DemandDates) :=
  if x.received && !x.restricted then x.tax+x.interest+x.additions+x.penalties else 0
/-- One period with the correct §3306(b) wages. The $100 statutory carveout
    and $500 deposit threshold under the 2025 Form 940 rules differ. -/
def quarterReport (x : UIQuarter) :=
  1 ≤ x.quarter && x.quarter ≤ 3 &&
    (x.priorYear || x.firstEmployerQuarter == x.quarter ||
      (x.firstEmployerQuarter == 2 && x.quarter == 3))
def periodFutaCents (x : UIQuarter) := Payroll.tax x.periodTaxableWages 60
def accumulatedUI (x : UIQuarter) := periodFutaCents x + x.priorUnpaidCents + x.otherNetTaxCents
def depositUI (x : UIQuarter) : Option Date := do
  guard (1 ≤ x.quarter && x.quarter ≤ 4 && (x.priorYear ||
    (1 ≤ x.firstEmployerQuarter && x.firstEmployerQuarter ≤ x.quarter)) && accumulatedUI x > 50000)
  Returns.following (Procedure.monthEndAfter ⟨2025,3*x.quarter,1⟩ 1) x.closed
def levelAgreement : PaymentSchedule :=
  ⟨Additions.proposalSame 10000 36 false (some true),⟨2025,4,25⟩,⟨2025,6,1⟩,.finances,
   some ⟨2025,5,2⟩,true,false,true,false,false,false,40000,16000,30,45⟩
def modifyNotice (x : PaymentSchedule) :=
  x.reasonedNotice.any (fun d => d.valid && (plusDays 30 d).stamp ≤ x.event.stamp)
def terminatePayment (x : PaymentSchedule) :=
  x.agreement && (x.issue == .jeopardy || (x.issue != .none && modifyNotice x))
def modifyPayment (x : PaymentSchedule) :=
  terminatePayment x && x.issue != .jeopardy && x.issue != .misleading
def affordablePlan (x : PaymentSchedule) : Bool := 2*x.agi ≤ 5*x.poverty
def planCharge (x : PaymentSchedule) :=
  if !x.agreement || (affordablePlan x && x.debit) then 0 else min x.fee x.originalCap
def planReimbursement (x : PaymentSchedule) :=
  if affordablePlan x && x.declinesBecauseUnable && x.completed then planCharge x else 0
def liabilityExtension (x : DeferredBill) : Option Date :=
  match x.source with
  | .returnShown =>
    if x.chapter == 11 then some (months x.due 12)
    else if x.abroad then none else some (months x.due 6)
  | .estateTax | .finalInstallment =>
    if x.chapter != 11 || !x.reasonable then none else
      let base := months x.due 120
      if x.source == .estateTax then some base else
        x.lastInstallment.map (fun d => Remedy.laterDate base (months d 12))
  | .deficiency | .unpaidClaim =>
    let n := Additions.maxMonthsForDeficiency ⟨x.chapter,x.hardship,x.reasonable,x.exceptional,x.neglect⟩
    if n == 0 || (x.source == .unpaidClaim && x.chapter != 1 && x.chapter != 12) then none
    else some (months x.due n)
  | .remainder => none
def postponedInterest (x : DeferredBill) :=
  if x.source == .remainder && x.remainderElection && x.chapter == 11 then
    x.precedentEnd.map (fun d => months d 6) else none
def estateRemainder : DeferredBill :=
  ⟨.remainder,⟨2025,3,9⟩,180000,11,false,true,false,false,false,true,none,some ⟨2028,2,1⟩⟩
def expectedCarryback (x : CarrybackBill) (us : Bool) :=
  Additions.extendedTax us ⟨x.yearStart, x.proper && (!x.consolidated || x.approvedConsolidation),
    x.returnTax,x.assessments,x.paid,x.reduction,x.errorAmount,x.jeopardy⟩
def endCarryback (x : CarrybackBill) :=
  let endDate := Procedure.monthEndAfter x.lossReturnDeadline 0
  if x.tentative.any (fun d => d.stamp ≤ endDate.stamp) then x.notice else some endDate

def expropriationTax (x : RecoveryDelay) :=
  (recoupLoss x.property).map (fun v => v.earlierIncrease+x.incrementalGainTax)
def splitSeizureTax (x : RecoveryDelay) :=
  let cash := x.property.cash
  x.election && 4*cash < totalRecovery x.property && (expropriationTax x).any (fun n => cash ≤ n)
def payableRecovery (x : RecoveryDelay) :=
  (expropriationTax x).getD 0 + x.deficiency
def acceleratedRecoveryCents (x : RecoveryDelay) : Nat :=
  let tax := payableRecovery x
  let left := 100*(tax-x.taxPaid)
  if !splitSeizureTax x then 0 else if x.defaulted then left else
    let threshold := min (25*totalRecovery x.property) (100*tax)
    let cash := x.property.cash+x.previouslyRecoveredNetMoney+x.netSaleMoney
    if x.propertySold || x.laterProperty then min left (100*cash-threshold-100*x.paidEarly) else 0
def firstRecoveryDate (x : RecoveryDelay) : Date :=
  months {x.firstDayNextTaxYear with day := 15} 3
def recoveryExtension (x : RecoveryDelay) :=
  if !splitSeizureTax x && x.hardship && (expropriationTax x).isSome then
    some (months x.regularDue 108) else none
def delayRecoveries : RecoveryDelay :=
  ⟨recoveredDebt,true,false,true,false,false,1680,0,71700,0,0,0,⟨2026,1,1⟩,⟨2026,4,15⟩⟩
inductive RequiredPayment where
  | demand (amount : Nat) (due : Option Date)
  | unemployment (period : Bool) (statutoryCents : Nat) (deposit : Option Date)
      (accumulatedCents : Nat) (annual : Option FUTABalance)
  | agreement (acceptance : Option Additions.Promise) (terminate modify : Bool)
      (initialReview : Option Date) (fee refund : Nat)
  | extend (base postponed : Option Date) (abroadDiscretion : Bool)
  | losses (federal california terminated : Nat) (endDate : Option Date)
  | recovery (qualifies : Bool) (first : Option Date) (eachCents earlyCents : Nat) (latest : Option Date)
  deriving Repr,DecidableEq,ToJson

def payOnDemandValue (x : DemandDates) : RequiredPayment :=
  .demand (demandTotal x) (if x.received && !x.restricted then some x.due else none)

def employerQuarterValue (x : UIQuarter) : RequiredPayment :=
  .unemployment (quarterReport x) (if quarterReport x then periodFutaCents x else 0)
    (depositUI x) (accumulatedUI x) (x.annual.bind employer940)

def agreementPriceValue (x : PaymentSchedule) : RequiredPayment :=
  .agreement (Additions.proposal x.terms).toOption (terminatePayment x) (modifyPayment x)
    (if x.agreement && x.partialCollection then some (months x.start 24) else none)
    (planCharge x) (planReimbursement x)

def postponeTaxValue (x : DeferredBill) : RequiredPayment :=
  .extend (some x.due) (liabilityExtension x)
    (x.source == .returnShown && x.abroad && x.chapter != 11)

def delayedRemainderValue (x : DeferredBill) : RequiredPayment :=
  let a := postponedInterest x
  .extend a (if x.reasonable then a.map (fun d => months d 36) else none) false

def anticipatedLossValue (x : CarrybackBill) : RequiredPayment :=
  let a := expectedCarryback x true
  .losses a (expectedCarryback x false) (x.previouslyDeferred-a)
    (if a > 0 then endCarryback x else none)

def recoveredInstallmentsValue (x : RecoveryDelay) : RequiredPayment :=
  let a := splitSeizureTax x
  .recovery a (if a then some (firstRecoveryDate x) else none)
    (if a then 10*payableRecovery x else 0) (acceleratedRecoveryCents x) (recoveryExtension x)

theorem plan_fee_debit_boundary :
    planCharge levelAgreement = 0 ∧
    planCharge {levelAgreement with agi := 40001} = 30 ∧
    planReimbursement {levelAgreement with debit := false, declinesBecauseUnable := true, completed := true} = 30 := by decide +kernel
theorem recovery_cash_prepaid :
    acceleratedRecoveryCents delayRecoveries = 1002000 ∧
    acceleratedRecoveryCents {delayRecoveries with taxPaid := 10020, paidEarly := 10020} = 0 := by decide +kernel
def payOnDemandRows (x : DemandDates) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val x.received (demandTotal x)],
   [checkIf (x.kind == .deficiency) "6212 and 6213"],
   [checkIf (x.kind == .receivership) "6873"],
   [checkIf (x.kind == .jeopardy) "Chapter 70"]]

def employerQuarterRows (x : UIQuarter) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := quarterReport x

  [[ok a],
   [ok (a && x.priorYear)],
   [ok (a && !x.priorYear)],
   [countIf (a && !x.priorYear && x.firstEmployerQuarter == x.quarter) x.quarter],
   [ok (a && !x.priorYear && x.firstEmployerQuarter == 2 && x.quarter == 3)],
   [day (depositUI x)],
   [pay a (periodFutaCents x)],
   [traceIf (a && accumulatedUI x ≤ 10000) "Statutory de minimis"]]

def agreementPriceRows (x : PaymentSchedule) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let t := x.terms.us
  let h := t.preceding5TaxYearsBothIfJoint
  let a := terminatePayment x
  let m := modifyPayment x

  List.flatten
    [[[ok x.agreement],
      [ok x.agreement],
      [ok (a && !m)],
      [ok (a && x.issue == .misleading)],
      [ok (a && x.issue == .jeopardy)],
      [ok (m && x.issue == .finances)],
      [ok (m && x.issue != .finances)],
      [ok (m && x.issue == .installmentMissed)],
      [ok (m && x.issue == .otherOverdue)],
      [ok (m && x.issue == .noUpdate)]],
     List.replicate 3 [ok (modifyNotice x)],
     [[ok (a && x.issue == .jeopardy)],
      [ok ((Additions.proposal x.terms).toOption.any (fun p => p.usRequiredToAcceptHere == some true))],
      [val (t.incomeTaxIndividual && t.excludingIncidentals ≤ 10000) t.excludingIncidentals],
      [ok (Additions.clean true h)],
      [ok h.anyMissedReturn],
      [ok h.priorUnpaidWhenDue],
      [ok h.enteredAgreement],
      [ok (t.requiredInformationSubmitted && t.financialInabilityAgencyFinding == some true)],
      [countIf (t.payAllWithinMonths ≤ 36) t.payAllWithinMonths],
      [ok t.agreeFutureCompliance],
      [dateIf (x.agreement && x.partialCollection) (months x.start 24)],
      [checkIf a "Independent administrative review"],
      [val x.agreement (planCharge x)],
      [val (affordablePlan x) x.agi],
      [val (affordablePlan x && x.debit) (planCharge x)],
      [val (affordablePlan x && x.declinesBecauseUnable && x.completed) (planReimbursement x)],
      [checkIf x.rejection "7122(e)"]]]

def postponeTaxRows (x : DeferredBill) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := liabilityExtension x
  let d (b : Bool) := day (if b then a else none)

  [[d (x.source == .returnShown), checkIf (x.abroad && x.source == .returnShown) "Determine period abroad"],
   [d (x.source == .estateTax || x.source == .finalInstallment)],
   [d (x.source == .estateTax)],
   [d (x.source == .finalInstallment)],
   [d (x.source == .estateTax || x.source == .finalInstallment)],
   [d (x.source == .deficiency && x.chapter != 11)],
   [d (x.source == .deficiency && x.chapter == 11)],
   [ok (x.source == .deficiency && x.neglect)],
   [d (x.source == .unpaidClaim)],
   [checkIf a.isSome "6503"],
   [checkIf a.isSome "6165 security"],
   [checkIf a.isSome "7508"]]

def delayedRemainderRows (x : DeferredBill) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := postponedInterest x

  [[day a, val a.isSome x.amount],
   [day (if x.reasonable then a.map (fun d => months d 36) else none)],
   [checkIf a.isSome "6165"]]

def anticipatedLossRows (x : CarrybackBill) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := expectedCarryback x true
  let d := if a > 0 then endCarryback x else none
  let early := x.tentative.any (fun t => t.stamp ≤ (Procedure.monthEndAfter x.lossReturnDeadline 0).stamp)

  List.flatten
    [[[val x.proper a],
      [ok x.proper],
      [val x.proper x.estimate],
      [ok x.proper],
      [val x.proper x.reduction],
      [val x.proper a],
      [ok x.proper],
      [ok (x.proper && x.receipt)],
      [val x.proper (x.returnTax+x.assessments-x.paid)],
      [day d],
      [day (if early then none else d)],
      [day (if early then d else none)],
      [val (x.previouslyDeferred > a) (x.previouslyDeferred-a)],
      [val (x.errorAmount > 0) x.errorAmount]],
     List.replicate 3 [traceIf (x.previouslyDeferred > a) "Original deadline on terminated amount"],
     [[ok x.jeopardy],
      [ok (x.consolidated && x.approvedConsolidation)]]]

def recoveredInstallmentsRows (x : RecoveryDelay) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := splitSeizureTax x

  List.flatten
    [[[ok (expropriationTax x).isSome],
      [ok (expropriationTax x).isSome],
      [val a x.property.cash],
      [dateIf a (firstRecoveryDate x), pay a (10*payableRecovery x)],
      [day (recoveryExtension x)]],
     List.replicate 3 [ok (a && (x.propertySold || x.laterProperty))],
     [[ok (a && x.propertySold)],
      [ok (a && x.laterProperty)],
      [val a x.netSaleMoney],
      [val a x.property.cash],
      [val a x.previouslyRecoveredNetMoney],
      [pay (a && !x.defaulted) (acceleratedRecoveryCents x)],
      [pay (a && !x.defaulted) (acceleratedRecoveryCents x)],
      [pay a (10*x.deficiency)],
      [checkIf (a || (recoveryExtension x).isSome) "Annual 6601 interest"],
      [val (expropriationTax x).isSome ((expropriationTax x).getD 0)],
      [val (expropriationTax x).isSome ((expropriationTax x).getD 0 - x.incrementalGainTax)],
      [val (expropriationTax x).isSome x.incrementalGainTax],
      [pay (a && x.defaulted) (acceleratedRecoveryCents x)],
      [checkIf a "6165"],
      [checkIf a "6503"]]]

inductive PaymentExtensionsQuestion where
  | payOnDemand (facts : DemandDates)
  | employerQuarter (facts : UIQuarter)
  | agreementPrice (facts : PaymentSchedule)
  | postponeTax (facts : DeferredBill)
  | delayedRemainder (facts : DeferredBill)
  | anticipatedLoss (facts : CarrybackBill)
  | recoveredInstallments (facts : RecoveryDelay)
  deriving Repr, ToJson, FromJson

def paymentExtensionsPlan : PaymentExtensionsQuestion → Plan TradeEffect
  | .payOnDemand x => ⟨"US:6155",payOnDemandRows x⟩
  | .employerQuarter x => ⟨"US:6157",employerQuarterRows x⟩
  | .agreementPrice x => ⟨"US:6159",agreementPriceRows x⟩
  | .postponeTax x => ⟨"US:6161",postponeTaxRows x⟩
  | .delayedRemainder x => ⟨"US:6163",delayedRemainderRows x⟩
  | .anticipatedLoss x => ⟨"US:6164",anticipatedLossRows x⟩
  | .recoveredInstallments x => ⟨"US:6167",recoveredInstallmentsRows x⟩

abbrev paymentExtensionsRule := readPlan paymentExtensionsPlan
theorem paymentExtensions_cases (k : String) (x : PaymentExtensionsQuestion) (v : Judgments TradeEffect) :
    resolve (paymentExtensionsRule k) x = some v ↔ permits (paymentExtensionsRule k) x v :=
  prescribed_effect _ _ _

def paymentExtensionsAnswer (x : PaymentExtensionsQuestion) :=
  some (match x with
    | .payOnDemand q => payOnDemandValue q
    | .employerQuarter q => employerQuarterValue q
    | .agreementPrice q => agreementPriceValue q
    | .postponeTax q => postponeTaxValue q
    | .delayedRemainder q => delayedRemainderValue q
    | .anticipatedLoss q => anticipatedLossValue q
    | .recoveredInstallments q => recoveredInstallmentsValue q)

def paymentExtensionsCalcRule (k : String) (x : PaymentExtensionsQuestion) : Option (Resolution RequiredPayment) := do
  let ok : Bool := match x with
    | .payOnDemand _ => k == "US:6155"
    | .employerQuarter _ => k == "US:6157"
    | .agreementPrice _ => k == "US:6159"
    | .postponeTax _ => k == "US:6161"
    | .delayedRemainder _ => k == "US:6163"
    | .anticipatedLoss _ => k == "US:6164"
    | .recoveredInstallments _ => k == "US:6167"
  guard ok
  let r ← paymentExtensionsAnswer x
  return .onlyWhen true r r

theorem paymentExtensionsCalc_exact (k : String) (x : PaymentExtensionsQuestion) (r : RequiredPayment) :
    resolve (paymentExtensionsCalcRule k) x = some r ↔ permits (paymentExtensionsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
