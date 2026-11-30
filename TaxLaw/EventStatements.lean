import TaxLaw.MarketEntries
import TaxLaw.SeparateReports
import TaxLaw.PlanInformation
import TaxLaw.StatementThresholds
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
namespace SecurityReceipt
deriving instance Repr,ToJson,FromJson for ReturnsData.Cash
end SecurityReceipt
inductive CourtCharge where
  | narcotic | federalRacket | laundering | stateSimilar | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PolicyActor where
  | acquirer | issuer | benefitPayer
  deriving Repr, DecidableEq, ToJson, FromJson

structure CashFilter where
  trade : ReturnsData.Cash
  trigger : Date
  foreignCurrency : Nat := 0
  prescribedNonpersonalInstruments : List Nat := []
  digitalAssets : Nat := 0
  courtClerk : Option CourtCharge := none
  licensedPoster : Bool := false
  complianceConcern : Bool := false
  ftb : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def cashReportAmount (x : CashFilter) :=
  x.trade.relatedCoveredCash+x.foreignCurrency+
    (x.prescribedNonpersonalInstruments.filter (fun n => n ≤ 10000)).sum
def commercial8300 (x : CashFilter) :=
  x.courtClerk.isNone && ReturnsData.cashReport {x.trade with relatedCoveredCash := cashReportAmount x}
def court8300 (x : CashFilter) :=
  x.courtClerk.any (· != .other) && cashReportAmount x > 10000
def machineReceipt (n : Nat) : CashFilter :=
  {trade := ⟨true,n,false,false,false⟩,trigger := ⟨2025,8,1⟩,digitalAssets := 1100}
structure GovernmentOrder where
  binding : Date
  appropriateOfficial : Bool
  coveredInquiry : Bool
  court : Bool
  estimated : Bool
  amount : Nat
  restoration : Nat
  compliance : Nat
  suppliedTreasury : Option Date
  deriving Repr, ToJson, FromJson

structure DisposedGift where
  received : Date
  dateSold : Date
  yearStart : Date
  yearClose : Date
  claimed170 : Bool
  securities : Bool
  exemptDisposition : Bool
  relatedUse : Bool
  certified : Bool
  intellectual : Bool
  groupValue : Nat
  gross : Nat
  netIntellectual : Nat
  closed : List Date
  deriving Repr, ToJson, FromJson

structure PolicyTransaction where
  actor : PolicyActor
  event : Date
  rescission : Option Date
  reportableSale : Bool
  indirect : Bool
  noticedTransfer : Bool
  riskIssuer : Bool
  onDeath : Bool
  exempted : Bool
  cash : Nat
  noncash : Nat
  investment : Nat
  closed : List Date
  deriving Repr, ToJson, FromJson

structure EarlyPremium where
  distribution : Date
  certifiedStatement : Bool
  allocatedPremium : Nat
  charges : Nat
  requested : Option Date
  closed : List Date
  deriving Repr, ToJson, FromJson

def soldWithinThree (x : DisposedGift) :=
  x.received.valid && x.dateSold.valid && x.claimed170 && !x.securities && !x.exemptDisposition &&
    x.groupValue > 5000 && x.received.stamp ≤ x.dateSold.stamp &&
    x.dateSold.stamp ≤ (Procedure.months x.received 36).stamp
def withinDecade (x : DisposedGift) :=
  x.received.valid && x.yearStart.valid && x.yearClose.valid && x.intellectual &&
    x.yearStart.stamp ≤ x.yearClose.stamp && x.yearStart.stamp < (Procedure.months x.received 120).stamp &&
    x.received.stamp ≤ x.yearClose.stamp
def authorityPayment (x : GovernmentOrder) :=
  x.binding.valid && x.appropriateOfficial && x.coveredInquiry && ReturnsData.settlementReport x.binding x.amount
def bindingAmount (x : GovernmentOrder) := if x.estimated then 50000 else x.amount
def carrierReport (x : PolicyTransaction) :=
  x.event.valid && !x.exempted && match x.actor with
    | .acquirer => x.reportableSale
    | .issuer => x.noticedTransfer && x.riskIssuer
    | .benefitPayer => x.onDeath && x.reportableSale
def rpssDate (x : PolicyTransaction) : Option Date := do
  guard (carrierReport x && x.actor == .acquirer && !x.indirect)
  let later := Remedy.laterDate (California.Statute.plusDays 20 x.event)
    (California.Statute.plusDays 5 (x.rescission.getD x.event))
  let stop : Date := ⟨x.event.year+1,1,15⟩
  Returns.following (if later.stamp > stop.stamp then stop else later) x.closed
def earlyStatement (x : EarlyPremium) :=
  x.requested.filter (fun d => d.valid && d.year == x.distribution.year)
def certifiedDistribution (x : EarlyPremium) :=
  x.distribution.valid && ReturnsData.qualifyingPremium x.distribution x.certifiedStatement

inductive EventObligation where
  | cash (federal clerk ftb : Bool) (cash statutoryDigital : Nat) (formDue statement : Option Date)
  | donor (dispose intellect copyCertification : Bool) (form8282 form8899 : Option Date)
  | government (report : Bool) (obligation restoration compliance : Nat) (copyOn : Option Date)
  | insurer (needed : Bool) (consideration investment : Nat) (issuerDeadline payeeDeadline : Option Date)
  | longTerm (needed : Bool) (amount : Nat) (early ordinaryCopy filing : Option Date)
  deriving Repr,DecidableEq,ToJson

def commercialCashValue (x : CashFilter) : EventObligation :=
  let a := commercial8300 x
  let b := court8300 x
  .cash (a || b) b (stateCopy "6050I" (a || b) false b false x.ftb)
    (cashReportAmount x) x.digitalAssets
    (if a || b then Returns.following (California.Statute.plusDays 15 x.trigger) x.closed else none)
    (if a || (b && !x.licensedPoster) then annualStatements x.trigger.year x.closed else none)

def donationDispositionValue (x : DisposedGift) : EventObligation :=
  let a := soldWithinThree x
  let b := withinDecade x && x.netIntellectual > 0
  .donor a b (a && x.relatedUse && x.certified)
    (if a then Returns.following (California.Statute.plusDays 125 x.dateSold) x.closed else none)
    (if b then Returns.following (Procedure.monthEndAfter x.yearClose 1) x.closed else none)

def governmentSettlementValue (x : GovernmentOrder) : EventObligation :=
  let due := authorityPayment x
  .government due (if due then bindingAmount x else 0) x.restoration x.compliance
    (if due then x.suppliedTreasury else none)

def policyStatementsValue (x : PolicyTransaction) : EventObligation :=
  let due := carrierReport x
  let byDate := if x.actor == .benefitPayer then annualStatements x.event.year x.closed
    else Returns.following ⟨x.event.year+1,2,15⟩ x.closed
  .insurer due (x.cash+x.noncash) x.investment (rpssDate x) (if due then byDate else none)

def earlyCareCopyValue (x : EarlyPremium) : EventObligation :=
  let a := certifiedDistribution x
  let y := x.distribution.year
  .longTerm a (x.allocatedPremium+x.charges) (if a then earlyStatement x else none)
    (if a then annualStatements y x.closed else none)
    (if a then Returns.following ⟨y+1,2,1⟩ x.closed else none)

theorem cash_transition_boundary :
    !commercial8300 (machineReceipt 10000) ∧ commercial8300 (machineReceipt 10001) := by decide +kernel
def commercialCashRows (x : CashFilter) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let n := cashReportAmount x
  let a := commercial8300 x
  let b := court8300 x

  List.flatten
    [[[val a n],
      [ok x.trade.businessReceipt]],
     List.replicate 7 [val a n],
     [[dateIf a x.trigger],
      [val a n],
      [ok (!a)],
      [ok x.trade.recognizedTitle31Duplicate],
      [ok x.trade.exceptedInstitution],
      [ok x.trade.whollyAbroadNotBroughtInByRegulation],
      [val true n],
      [val true x.foreignCurrency],
      [val true (n-x.trade.relatedCoveredCash-x.foreignCurrency)],
      [val true x.digitalAssets, traceIf (x.digitalAssets > 0) "Announcement 2024-4"],
      [val true (n-x.trade.relatedCoveredCash-x.foreignCurrency)]],
     List.replicate 3 [val a n],
     [[day (if a then annualStatements x.trigger.year x.closed else none)]],
     List.replicate 5 [checkIf x.complianceConcern "Statutory interference prohibition"],
     List.replicate 6 [val b n],
     [[ok (b && !x.licensedPoster)],
      [val b n],
      [dateIf b x.trigger],
      [val b n],
      [val b n],
      [ok (b && x.courtClerk == some .narcotic)],
      [ok (b && x.courtClerk == some .federalRacket)],
      [ok (b && x.courtClerk == some .laundering)],
      [ok (b && x.courtClerk == some .stateSimilar)],
      [traceIf b "Notify US attorneys for residence and offense jurisdictions"]],
     List.replicate 3 [ok (b && !x.licensedPoster)]]

def donationDispositionRows (x : DisposedGift) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := soldWithinThree x
  let b := withinDecade x && x.netIntellectual > 0

  List.flatten
    [List.replicate 3 [ok a],
     [[dateIf a x.received],
      [val a x.gross],
      [dateIf a x.dateSold],
      [ok a],
      [ok (a && x.relatedUse)],
      [ok (a && x.relatedUse && x.certified)],
      [val (x.claimed170 && !x.securities) x.groupValue],
      [val (x.claimed170 && !x.securities) x.groupValue],
      [ok x.securities]],
     List.replicate 3 [ok b],
     [[dateIf b x.received],
      [val b x.netIntellectual],
      [ok b],
      [ok b],
      [dateIf (withinDecade x) x.yearClose],
      [traceIf (a || b) "Give copy to donor"]]]

def governmentSettlementRows (x : GovernmentOrder) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := authorityPayment x

  List.flatten
    [[[val a (bindingAmount x)],
      [val a (bindingAmount x)],
      [val a x.restoration],
      [val a x.compliance],
      [ok x.coveredInquiry],
      [ok x.coveredInquiry],
      [ok (a && x.court)],
      [ok (a && !x.court)],
      [ok (x.amount ≥ 600)],
      [val (x.binding.year ≥ 2022) 50000]],
     List.replicate 4 [val a (bindingAmount x)],
     [[day (if a then x.suppliedTreasury else none)],
      [ok x.appropriateOfficial]]]

def policyStatementsRows (x : PolicyTransaction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := carrierReport x
  let acq := a && x.actor == .acquirer
  let seller := a && x.actor == .issuer
  let death := a && x.actor == .benefitPayer

  List.flatten
    [List.replicate 3 [ok acq],
     [[dateIf acq x.event],
      [ok acq],
      [val acq (x.cash+x.noncash)],
      [day (rpssDate x)],
      [ok acq],
      [traceIf acq "Issuer copy may omit amount"],
      [ok seller],
      [ok seller],
      [val seller x.investment]],
     List.replicate 4 [ok seller],
     List.replicate 3 [ok death],
     [[dateIf death x.event],
      [val death x.cash],
      [val death x.investment]],
     List.replicate 3 [ok death],
     [[ok x.reportableSale],
      [val acq (x.cash+x.noncash)],
      [ok x.reportableSale],
      [ok x.riskIssuer],
      [ok (x.reportableSale && x.onDeath)]]]

def earlyCareCopyRows (x : EarlyPremium) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := certifiedDistribution x

  List.flatten
    [[[dateIf a ⟨x.distribution.year+1,2,1⟩]],
     List.replicate 4 [ok a],
     [[val a x.allocatedPremium]],
     List.replicate 3 [ok a],
     [[val a (x.allocatedPremium+x.charges)],
      [day (if a then annualStatements x.distribution.year x.closed else none)],
      [val a x.allocatedPremium],
      [day (if a then earlyStatement x else none)]]]

inductive EventNotificationsQuestion where
  | commercialCash (facts : CashFilter)
  | donationDisposition (facts : DisposedGift)
  | governmentSettlement (facts : GovernmentOrder)
  | policyStatements (facts : PolicyTransaction)
  | earlyCareCopy (facts : EarlyPremium)
  deriving Repr, ToJson, FromJson

def eventNotificationsPlan : EventNotificationsQuestion → Plan TradeEffect
  | .commercialCash x => ⟨"US:6050I",commercialCashRows x⟩
  | .donationDisposition x => ⟨"US:6050L",donationDispositionRows x⟩
  | .governmentSettlement x => ⟨"US:6050X",governmentSettlementRows x⟩
  | .policyStatements x => ⟨"US:6050Y",policyStatementsRows x⟩
  | .earlyCareCopy x => ⟨"US:6050Z",earlyCareCopyRows x⟩

abbrev eventNotificationsRule := readPlan eventNotificationsPlan
theorem eventNotifications_cases (k : String) (x : EventNotificationsQuestion) (v : Judgments TradeEffect) :
    resolve (eventNotificationsRule k) x = some v ↔ permits (eventNotificationsRule k) x v :=
  prescribed_effect _ _ _

def eventNotificationsAnswer (x : EventNotificationsQuestion) :=
  some (match x with
    | .commercialCash q => commercialCashValue q
    | .donationDisposition q => donationDispositionValue q
    | .governmentSettlement q => governmentSettlementValue q
    | .policyStatements q => policyStatementsValue q
    | .earlyCareCopy q => earlyCareCopyValue q)

def eventNotificationsCalcRule (k : String) (x : EventNotificationsQuestion) : Option (Resolution EventObligation) := do
  let ok : Bool := match x with
    | .commercialCash _ => k == "US:6050I"
    | .donationDisposition _ => k == "US:6050L"
    | .governmentSettlement _ => k == "US:6050X"
    | .policyStatements _ => k == "US:6050Y"
    | .earlyCareCopy _ => k == "US:6050Z"
  guard ok
  let r ← eventNotificationsAnswer x
  return .onlyWhen true r r

theorem eventNotificationsCalc_exact (k : String) (x : EventNotificationsQuestion) (r : EventObligation) :
    resolve (eventNotificationsCalcRule k) x = some r ↔ permits (eventNotificationsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
