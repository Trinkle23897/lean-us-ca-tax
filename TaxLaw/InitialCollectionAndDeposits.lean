import TaxLaw.MarketEntries
import TaxLaw.CollectionNotice
import TaxLaw.TrustDeposits
import TaxLaw.ReleaseClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
inductive TimedDeposit where
  | ordinary | communication | airRegular | airOther | airFreight | otherExcise | ozone | recreation | payroll | tobaccoAlcohol
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OffensivePractice where
  | none | threats | profanity | persistent | undisclosed | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DebtExclusion where
  | none | dead | minor | combat | stolenIdentity | disability
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DebtMethod where
  | cash | electronic | draft | check | moneyOrder | debit | credit | guaranteed
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PaymentData where
  | processing | servicing | risk | assignment | audit | law | investigation | marketing
  deriving Repr, DecidableEq, ToJson, FromJson
structure DepositDate where
  category : TimedDeposit
  taxPeriodDate : Date
  dueOtherwise : Date
  balance : Nat
  depositRequired : Bool
  semimonthly : Bool
  eftRequired : Bool
  authorizedBank : Bool
  closed : List Date
  history : Option Payroll.Delay
  deriving Repr, ToJson, FromJson

structure ContactLimits where
  localMinute : Nat
  practice : OffensivePractice
  otherwiseKnown : Bool
  inconvenient : Bool
  priorConsent : Bool
  counsel : Bool
  nonresponse : Bool
  workplaceBar : Bool
  deriving Repr, ToJson, FromJson

structure SupportRecovery where
  demand : Date
  amount : Nat
  wages : Nat
  garnished : Nat
  certified : Bool
  firstForPerson : Bool
  adjustment : Bool
  deriving Repr, ToJson, FromJson

structure ContractFunds where
  fiscalEnd : Date
  approvedContract : Bool
  subcontractor : Bool
  contactAssuranceNotices : Bool
  approvedOther : Bool
  returnRequested : Bool
  disaster : Bool
  offeredMonths : Nat
  recovered : Nat
  contractorCharges : Nat
  transfer : Nat
  carried : Nat
  directStaff : Nat
  otherOverhead : Nat
  reimbursed : Nat
  management : Nat
  reportNumber : Nat
  deriving Repr, ToJson, FromJson

structure TenderPayment where
  method : DebtMethod
  useFor : PaymentData
  amount : Nat
  chargedBack : Nat
  guaranteed : Nat
  governmentFee : Nat
  recouped : Nat
  accepted : Bool
  collected : Bool
  procedure : Bool
  issuerOrAgent : Bool
  directParticipant : Bool
  titleA : Bool
  forStamps : Bool
  requested : Bool
  estate : Bool
  deriving Repr, ToJson, FromJson

structure ReferredDebt where
  account : ContractFunds
  collectible : Bool := true
  removed : Bool := false
  assessment : Date
  considered : Date
  assigned : Bool := true
  lastContactOrAssignment : Option Date := none
  agreementOrOffer : Bool := false
  innocentSpouse : Bool := false
  exclusion : DebtExclusion := .none
  agiAndPoverty : Option (Int × Nat) := none
  defendedOrLevied : Bool := false
  appeal : Bool := false
  deriving Repr,ToJson,FromJson

def alternativeDeposit (x : DepositDate) :=
  [TimedDeposit.communication,.airRegular,.airOther,.airFreight].contains x.category
def septemberDeposit (x : DepositDate) :=
  let t := x.taxPeriodDate
  let earlyEnd := if x.eftRequired then 11 else 10
  let lateEnd := if x.eftRequired then 26 else 25
  let first := t.month == 9 && t.day ≤ earlyEnd
  x.depositRequired && x.semimonthly &&
    ((alternativeDeposit x && first) ||
      (x.category == .ozone && (first || (t.month == 8 && 16 ≤ t.day))) ||
      (x.category == .otherExcise && t.month == 9 && 16 ≤ t.day && t.day ≤ lateEnd))
def septemberDay (x : DepositDate) : Date :=
  ⟨x.taxPeriodDate.year,9,if x.eftRequired then 29 else 28⟩
def septemberDue (x : DepositDate) : Date :=
  let d := septemberDay x
  match civilDay d % 7 with
  | 5 => {d with day := d.day-1}
  | 6 => plusDays 1 d
  | _ => d
def nextBankingDeposit (x : DepositDate) :=
  x.depositRequired && x.category == .payroll && x.balance ≥ 100000
def statutoryDepositDate (x : DepositDate) : Option Date := do
  let event := x.taxPeriodDate
  guard event.valid
  if septemberDeposit x then return septemberDue x
  if nextBankingDeposit x then TraderRights.businessAfter event 1 x.closed
  else if x.depositRequired && x.semimonthly && (x.category == .communication || x.category == .airRegular) then
    let period := Procedure.months {event with day := if event.day ≤ 15 then 7 else 22} 1
    TraderRights.businessAfter period 3 x.closed
  else if x.dueOtherwise.valid then some x.dueOtherwise else none
def restrictedContact (x : ContactLimits) :=
  DueProcess.forbidden ⟨x.priorConsent,
    x.inconvenient || (!x.otherwiseKnown && (x.localMinute ≤ 480 || x.localMinute ≥ 1260)),
    x.counsel,x.nonresponse,x.workplaceBar,x.practice != .none⟩
def activeDebtFacts (x : ReferredDebt) : DueProcess.DebtReferral :=
  let days := x.lastContactOrAssignment.map (fun d => civilDay x.considered-civilDay d)
  ⟨x.collectible && x.assessment.stamp ≤ x.considered.stamp,x.removed,
    !x.assigned && x.considered.stamp > (Procedure.months x.assessment 24).stamp,
    if x.assigned then days else none, x.agreementOrOffer,x.innocentSpouse,x.exclusion != .none,
    x.agiAndPoverty,x.defendedOrLevied || x.appeal⟩
def useContractFunds (x : ContractFunds) :=
  x.approvedContract && x.offeredMonths ≤ 84 &&
    (!x.subcontractor || (x.approvedOther && !x.contactAssuranceNotices))
def retainedFees (x : ContractFunds) :=
  if useContractFunds x then min x.contractorCharges (x.recovered/4) else 0
def complianceTransfer (x : ContractFunds) :=
  if useContractFunds x then min x.transfer (x.recovered/4) else 0
def coreCollectionCosts (x : ContractFunds) := x.directStaff+x.otherOverhead+x.reimbursed
def allowedSupervision (x : ContractFunds) :=
  let budget := x.carried+complianceTransfer x
  min x.management (min (coreCollectionCosts x/9) (budget/10))
def allowableFundOutlay (x : ContractFunds) :=
  min (coreCollectionCosts x + allowedSupervision x) (x.carried+complianceTransfer x)
def recoveriesAccount : ContractFunds :=
  ⟨⟨2025,9,30⟩,true,false,false,false,false,false,84,80000,21000,20000,0,8000,600,400,1500,2⟩
def referredExample : ReferredDebt :=
  {account := recoveriesAccount,assessment := ⟨2022,2,1⟩,considered := ⟨2025,6,1⟩,assigned := false}
def tenderedAmount (x : TenderPayment) :=
  if x.accepted && x.collected then x.amount-x.chargedBack else 0
def guaranteeLien (x : TenderPayment) :=
  if !x.accepted || x.collected then 0 else
    if x.method == .draft || x.method == .moneyOrder then x.amount else min x.amount x.guaranteed
def cardTender (x : TenderPayment) := x.method == .debit || x.method == .credit
def authorizedCardUse (x : TenderPayment) :=
  cardTender x && match x.useFor with
  | .processing => true
  | .servicing => x.issuerOrAgent
  | .marketing => false
  | _ => x.directParticipant && x.procedure
def receiptNumbers (x : TenderPayment) :=
  if !x.requested || tenderedAmount x == 0 || x.forStamps then 0 else if x.estate then 2 else 1
def governmentTenderFee (x : TenderPayment) :=
  if cardTender x && x.titleA then min x.recouped x.governmentFee else x.governmentFee
def acceptedDraft : TenderPayment :=
  ⟨.draft,.processing,18000,0,18000,0,0,true,true,false,false,false,false,false,true,true⟩

inductive CollectionOutcome where
  | remittance (byDate : Option Date) (feeCents : Option Nat)
  | initialDemand (status : DueProcess.Timing)
  | forbidden (contact : Bool)
  | support (assess wagesProtected : Nat) (stayThrough : Option Date) (feeBar : Bool)
  | contract (refer eligible : Bool) (fees transfer supervision maximumOutlay : Nat)
  | paid (amount stillDue guarantee receipts fee : Nat) (authorizedUse : Bool)
  deriving Repr,DecidableEq,ToJson
def contractorResult (x : ReferredDebt) :=
  let a := x.account
  CollectionOutcome.contract (DueProcess.referralRequired (activeDebtFacts x)) (useContractFunds a)
    (retainedFees a) (complianceTransfer a) (allowedSupervision a) (allowableFundOutlay a)
def paymentMethodResult (x : TenderPayment) :=
  let p := tenderedAmount x
  CollectionOutcome.paid p (x.amount-p) (guaranteeLien x) (receiptNumbers x)
    (governmentTenderFee x) (authorizedCardUse x)

def exciseDueDayValue (x : DepositDate) : CollectionOutcome :=
  .remittance (statutoryDepositDate x) (x.history.bind fun h =>
    (Payroll.assess h).toOption.map (·.amountCents))

def disasterDemandValue (x : DueProcess.Demand) : CollectionOutcome :=
  .initialDemand (DueProcess.assessNotice x)

def contactBarValue (x : ContactLimits) : CollectionOutcome :=
  .forbidden (restrictedContact x)

def certifiedSupportValue (x : SupportRecovery) : CollectionOutcome :=
  .support (if x.certified then x.amount else 0) (if x.certified then min x.wages x.garnished else 0)
    (if x.certified && x.firstForPerson then some (plusDays 60 x.demand) else none)
    (x.certified && x.adjustment)

def contractRecoveryValue (x : ReferredDebt) : CollectionOutcome :=
  contractorResult x

def complianceOutlayValue (x : ReferredDebt) : CollectionOutcome :=
  contractorResult x

def commercialPaymentValue (x : TenderPayment) : CollectionOutcome :=
  paymentMethodResult x

def paymentReceiptsValue (x : TenderPayment) : CollectionOutcome :=
  paymentMethodResult x

theorem installment_fee_separate_caps :
    retainedFees recoveriesAccount = 20000 ∧ complianceTransfer recoveriesAccount = 20000 ∧
    allowedSupervision recoveriesAccount = 1000 := by decide +kernel
theorem creditor_receipts_respect_guarantee :
    receiptNumbers acceptedDraft = 2 ∧ guaranteeLien {acceptedDraft with collected := false} = 18000 ∧
    receiptNumbers {acceptedDraft with collected := false} = 0 := by decide +kernel
theorem demand_disaster_date :
    !(DueProcess.assessNotice (DueProcess.flood 26 false)).demandTooEarly ∧
    (DueProcess.assessNotice (DueProcess.flood 27 false)).demandTooEarly := by decide +kernel
def exciseDueDayRows (x : DepositDate) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let d := civilDay (septemberDay x) % 7
  let s := septemberDeposit x
  let early (b : Bool) := dateIf (s && b && alternativeDeposit x) (septemberDue x)
  let late (b : Bool) := dateIf (s && b && !alternativeDeposit x) (septemberDue x)

  [[day (statutoryDepositDate x)],
   [ok (x.category != .ordinary)],
   [ok x.authorizedBank],
   [dateIf (x.category == .recreation) x.dueOtherwise],
   [day (if !s && x.semimonthly && (x.category == .airRegular || x.category == .communication) then statutoryDepositDate x else none)],
   [early true],
   [early (d > 4)],
   [early (d == 5)],
   [early (d == 6)],
   [early (!x.eftRequired)],
   [late (x.category == .otherExcise)],
   [late (x.category == .ozone)],
   [late (x.category == .ozone && x.taxPeriodDate.month == 8)],
   [late (x.category == .ozone && x.taxPeriodDate.month == 9)],
   [late (x.category == .ozone)],
   [late (!x.eftRequired)],
   [late (d > 4)],
   [late (d == 5)],
   [late (d == 6)],
   [day (if nextBankingDeposit x then statutoryDepositDate x else none)],
   [ok x.eftRequired],
   [ok (x.depositRequired && !x.eftRequired)],
   [ok x.depositRequired],
   [ok x.depositRequired],
   [ok x.eftRequired],
   [ok (x.eftRequired && x.category == .tobaccoAlcohol)]]

def disasterDemandRows (x : DueProcess.Demand) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := DueProcess.assessNotice x

  [[dateIf true a.nominalNoticeDeadline, ok a.conformsToBothTests],
   [traceIf a.demandTooEarly "Premature demand"],
   [dateIf a.mustUseNewDisasterRule a.paymentCutoff]]

def contactBarRows (x : ContactLimits) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let b := !x.priorConsent

  [[ok b],
   [ok (b && x.inconvenient)],
   [ok (b && x.counsel && !x.nonresponse)],
   [ok (b && x.workplaceBar)],
   [countIf (!x.otherwiseKnown) x.localMinute],
   [ok (x.practice != .none)],
   [ok (x.practice == .threats)],
   [ok (x.practice == .profanity)],
   [ok (x.practice == .persistent)],
   [ok (x.practice == .undisclosed)],
   [checkIf (restrictedContact x) "7433"]]

def certifiedSupportRows (x : SupportRecovery) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val x.certified x.amount],
   [val x.certified 0],
   [traceIf x.certified "6334(a)(4),(6),(8) inapplicable"],
   [val x.certified (min x.wages x.garnished)],
   [dateIf (x.certified && x.firstForPerson) (plusDays 60 x.demand)],
   [val (x.certified && x.adjustment) 0],
   [checkIf x.certified "State forum"]]

def contractRecoveryRows (x : ReferredDebt) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let f := activeDebtFacts x
  let a := x.account
  let c := useContractFunds a

  List.flatten
    [List.replicate 4 [ok c],
     [[countIf c a.offeredMonths],
      [ok c],
      [ok c]],
     List.replicate 4 [traceIf a.subcontractor "No contact, quality assurance or notices"],
     [[ok (a.subcontractor && a.approvedOther)]],
     List.replicate 3 [ok (DueProcess.referralRequired f)],
     [[ok x.removed],
      [ok f.unassignedMoreThanTwoYearsAfterAssessment],
      [num (f.assignedNoCollectionInteractionDays.filter (· > 365))],
      [ok f.outstandingPotentiallyCollectible],
      [ok (DueProcess.barredReferral f)],
      [ok x.agreementOrOffer],
      [ok x.innocentSpouse],
      [ok (x.exclusion != .none)],
      [ok (x.exclusion == .dead)],
      [ok (x.exclusion == .minor)],
      [ok (x.exclusion == .combat)],
      [ok (x.exclusion == .stolenIdentity)],
      [ok (x.exclusion == .disability)],
      [ok (x.agiAndPoverty.any (fun q => q.1 ≤ 2*(q.2 : Int)))],
      [ok x.defendedOrLevied],
      [ok x.appeal],
      [val c (retainedFees a + complianceTransfer a)],
      [val c (retainedFees a)],
      [val c (complianceTransfer a)]],
     List.replicate 4 [ok c],
     [[ok (c && a.disaster)],
      [ok (c && a.disaster)],
      [ok (c && a.disaster && a.returnRequested)]],
     List.replicate 3 [dateIf c (plusDays 90 a.fiscalEnd)],
     [[val c a.recovered],
      [dateIf c (plusDays 90 a.fiscalEnd)],
      [val c (retainedFees a)],
      [dateIf c (plusDays 90 a.fiscalEnd)]],
     List.replicate 3 [ok (c && a.reportNumber ≥ 2 && a.reportNumber % 2 == 0)],
     [[checkIf c "7433A"],
      [checkIf c "7811"]]]

def complianceOutlayRows (x : ReferredDebt) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := x.account

  List.flatten
    [List.replicate 3 [val true (complianceTransfer a)],
     [[val true (allowableFundOutlay a)],
      [val true (allowableFundOutlay a)],
      [dateIf true ⟨a.fiscalEnd.year+1,3,31⟩],
      [val true (complianceTransfer a)],
      [checkIf true "Current and following year estimates"],
      [checkIf true "Current and following year estimates"],
      [val true a.directStaff],
      [val true a.directStaff],
      [val true (allowableFundOutlay a)],
      [val true a.directStaff],
      [val true (a.otherOverhead+allowedSupervision a)],
      [val true a.reimbursed],
      [val true (allowedSupervision a)]]]

def commercialPaymentRows (x : TenderPayment) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let g := guaranteeLien x
  let u := authorizedCardUse x

  List.flatten
    [[[val x.accepted (tenderedAmount x)],
      [val x.accepted (x.amount-tenderedAmount x)],
      [val (g > 0) g],
      [val (x.method == .draft) g],
      [val (x.method == .moneyOrder) g],
      [val (x.guaranteed > 0) g],
      [val (g > 0) g]],
     List.replicate 5 [ok x.accepted],
     [[val x.accepted (governmentTenderFee x)]],
     List.replicate 6 [ok (x.accepted && x.method == .credit)],
     [[traceIf (cardTender x && !u) "Restrict use"],
      [ok (u && x.useFor == .servicing)],
      [ok (u && x.procedure && x.directParticipant)],
      [ok (u && x.useFor == .risk)],
      [ok (u && x.useFor == .assignment)],
      [ok (u && x.useFor == .audit)],
      [ok (u && x.useFor == .law)],
      [ok (u && x.useFor == .investigation)],
      [ok (u && x.procedure && x.directParticipant)],
      [checkIf (cardTender x && !u) "7431"]]]

def paymentReceiptsRows (x : TenderPayment) : TradeRows :=


  [[countIf x.requested (receiptNumbers x)],
   [countIf (x.estate && x.requested) (receiptNumbers x)],
   [checkIf true "6051"],
   [checkIf x.estate "2204"]]

inductive InitialCollectionQuestion where
  | exciseDueDay (facts : DepositDate)
  | disasterDemand (facts : DueProcess.Demand)
  | contactBar (facts : ContactLimits)
  | certifiedSupport (facts : SupportRecovery)
  | contractRecovery (facts : ReferredDebt)
  | complianceOutlay (facts : ReferredDebt)
  | commercialPayment (facts : TenderPayment)
  | paymentReceipts (facts : TenderPayment)
  deriving Repr, ToJson, FromJson

def initialCollectionPlan : InitialCollectionQuestion → Plan TradeEffect
  | .exciseDueDay x => ⟨"US:6302",exciseDueDayRows x⟩
  | .disasterDemand x => ⟨"US:6303",disasterDemandRows x⟩
  | .contactBar x => ⟨"US:6304",contactBarRows x⟩
  | .certifiedSupport x => ⟨"US:6305",certifiedSupportRows x⟩
  | .contractRecovery x => ⟨"US:6306",contractRecoveryRows x⟩
  | .complianceOutlay x => ⟨"US:6307",complianceOutlayRows x⟩
  | .commercialPayment x => ⟨"US:6311",commercialPaymentRows x⟩
  | .paymentReceipts x => ⟨"US:6314",paymentReceiptsRows x⟩

abbrev initialCollectionRule := readPlan initialCollectionPlan
theorem initialCollection_cases (k : String) (x : InitialCollectionQuestion) (v : Judgments TradeEffect) :
    resolve (initialCollectionRule k) x = some v ↔ permits (initialCollectionRule k) x v :=
  prescribed_effect _ _ _

def initialCollectionAnswer (x : InitialCollectionQuestion) :=
  some (match x with
    | .exciseDueDay q => exciseDueDayValue q
    | .disasterDemand q => disasterDemandValue q
    | .contactBar q => contactBarValue q
    | .certifiedSupport q => certifiedSupportValue q
    | .contractRecovery q => contractRecoveryValue q
    | .complianceOutlay q => complianceOutlayValue q
    | .commercialPayment q => commercialPaymentValue q
    | .paymentReceipts q => paymentReceiptsValue q)

def initialCollectionCalcRule (k : String) (x : InitialCollectionQuestion) : Option (Resolution CollectionOutcome) := do
  let ok : Bool := match x with
    | .exciseDueDay _ => k == "US:6302"
    | .disasterDemand _ => k == "US:6303"
    | .contactBar _ => k == "US:6304"
    | .certifiedSupport _ => k == "US:6305"
    | .contractRecovery _ => k == "US:6306"
    | .complianceOutlay _ => k == "US:6307"
    | .commercialPayment _ => k == "US:6311"
    | .paymentReceipts _ => k == "US:6314"
  guard ok
  let r ← initialCollectionAnswer x
  return .onlyWhen true r r

theorem initialCollectionCalc_exact (k : String) (x : InitialCollectionQuestion) (r : CollectionOutcome) :
    resolve (initialCollectionCalcRule k) x = some r ↔ permits (initialCollectionCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
