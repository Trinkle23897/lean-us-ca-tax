import TaxLaw.MarketEntries
import TaxLaw.ReportingIncome
import TaxLaw.AutoInterest
import TaxLaw.TribalPurposeAndCatch

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive OtherPayer where
  | ordinary | government | federalCorporate | fedExempt6050M | otherExempt
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PayerReason where
  | services | buySell | deposit | similar | tips6053 | fsa | hra | deferred | include409A | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure PayerWork where
  reason : PayerReason
  dollars : Nat
  payor : OtherPayer := .ordinary
  year : Nat := 2025
  inBusiness : Bool := true
  ordinaryEligible : Bool := true
  otherRequiredStatement : Bool := false
  foreignCollection : Bool := false
  consumerProductsNonStore : Bool := false
  nonEmployeeTips : Nat := 0
  overtime : Nat := 0
  otherwiseComplete : Bool := false
  ftbCopy : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def buyerSales (x : PayerWork) :=
  [PayerReason.buySell,.deposit,.similar].contains x.reason
def payerCategory (x : PayerWork) : ReturnsData.Source :=
  if x.reason == .services then .service else if buyerSales x then .directResale else .fixedOther
def servicePayor (x : PayerWork) :=
  (x.payor == .federalCorporate || x.ordinaryEligible) &&
  (x.inBusiness || x.payor != .ordinary) && x.payor != .fedExempt6050M && x.payor != .otherExempt
def payerEligible (x : PayerWork) :=
  if x.reason == .services then servicePayor x else
    x.ordinaryEligible && x.inBusiness && (!buyerSales x || x.consumerProductsNonStore) &&
      ![PayerReason.tips6053,.fsa,.hra].contains x.reason
def payerAggregate (x : PayerWork) : ReturnsData.Aggregate :=
  ⟨payerCategory x,x.year,payerEligible x,x.dollars,x.otherRequiredStatement,false⟩
def annualStatements (y : Nat) (closed : List Date) :=
  Returns.following ⟨y+1,1,31⟩ closed
def stateCopy (codeNo : String) (required newer sales taxExempt consent : Bool) :=
  ReturnsData.incorporated ⟨codeNo,required,newer,sales,taxExempt,consent,true⟩

structure NetworkRecord where
  coverage : ReturnsData.Network
  year : Nat
  foreignAddressExcluded : Bool := false
  intermediary : Bool := false
  facilitator : Bool := false
  government : Bool := false
  cashTips : Nat := 0
  otherwiseComplete : Bool := false
  business : Option ReturnsData.SideBusiness := none
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def coveredPlatform (x : NetworkRecord) :=
  {x.coverage with belongsToCoveredNetwork := x.coverage.belongsToCoveredNetwork && !x.foreignAddressExcluded}
def incomePlatform (x : NetworkRecord) : Option ReturnsData.Fees := do
  let p ← x.business
  let payor := coveredPlatform x
  guard (x.year == 2025)
  (ReturnsData.paidThroughPlatform {p with payor}).toOption
def networkService : NetworkRecord :=
  let w := ReturnsData.extraPay 200 25000 7000 true false
  {coverage := w.payor, year := 2025, business := some w}

structure ConsumerLender where
  business : Bool
  fromIndividualOnSPVL : Bool
  year : Nat
  interest : Nat
  principal : Nat
  origin : Date
  exact2025AmountAvailable : Option Date := none
  buyer : Option Interest.AutoClaim := none
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def yearLender (x : ConsumerLender) : Interest.Lender :=
  ⟨x.year,x.business,x.fromIndividualOnSPVL && x.origin.valid && 2025 ≤ x.origin.year && x.origin.year ≤ x.year,
   x.interest,x.exact2025AmountAvailable.any (fun d => d.valid && d.stamp ≥ x.origin.stamp &&
     (annualStatements x.year x.closed).any (fun e => d.stamp ≤ e.stamp))⟩
def autoTax (x : ConsumerLender) : Option (Int × Int × Int) := do
  let s ← x.buyer
  let c ← s.loans.head?
  guard (x.year == 2025 && s.loans.length == 1 && c.origin.date == x.origin &&
    c.refinancing.isNone && c.allocableOriginalInterest == x.interest && x.fromIndividualOnSPVL)
  let y ← (Interest.autoReturn s).toOption
  return (y.onSchedule1A,portfolioTaxes y.owner)
def reportedVehicle : ConsumerLender :=
  {business := true,fromIndividualOnSPVL := true,year := 2025,interest := 4200,
   principal := 35000,origin := ⟨2025,2,1⟩,exact2025AmountAvailable := some ⟨2026,1,31⟩,
   buyer := some (Interest.loanSample 97000 true)}
structure AnnualPayee where
  federallyRequired : Bool
  stateRequired : Option Bool
  statementDue : Option Date
  amount : Nat
  transitionAvailable : Bool
  deriving Repr,DecidableEq,ToJson
def payeeStatus (codeNo : String) (x : PayerWork) : Option AnnualPayee := do
  let a := payerAggregate x
  guard (ReturnsData.within a && ReturnsData.parent a.source == codeNo)
  let required := ReturnsData.basic a
  let ca := stateCopy codeNo required false (buyerSales x) false x.ftbCopy
  return ⟨required,some ca,if required then annualStatements x.year x.closed else none,
    x.dollars,required && x.year == 2025 && x.otherwiseComplete &&
      (x.nonEmployeeTips > 0 || (codeNo == "6041" && x.overtime > 0))⟩
def networkStatus (x : NetworkRecord) : AnnualPayee :=
  let net := coveredPlatform x
  let required := ReturnsData.federalK net
  ⟨required,some (ReturnsData.stateK net),if required then annualStatements x.year x.closed else none,
    net.reportableGrossDollars,required && x.year == 2025 && x.otherwiseComplete && !net.cardNotThirdParty && x.cashTips > 0⟩
def vehicleStatement (x : ConsumerLender) : AnnualPayee :=
  let n := yearLender x
  let required := Interest.reportable n
  ⟨required,none,if required then annualStatements x.year x.closed else none,
    x.interest,Interest.reporting n == .satisfiedNo6721or6722⟩
inductive AnnualPayerResult where
  | information (receipt : Option AnnualPayee)
  | settlement (receipt : AnnualPayee) (income : Option ReturnsData.Fees)
  | automobile (receipt : AnnualPayee) (deductionAndTaxes : Option (Int × Int × Int))
  deriving Repr,DecidableEq,ToJson

def businessPayeeValue (x : PayerWork) : AnnualPayerResult :=
  .information (payeeStatus "6041" x)

def directServiceValue (x : PayerWork) : AnnualPayerResult :=
  .information (payeeStatus "6041A" x)

def networkSalesValue (x : NetworkRecord) : AnnualPayerResult :=
  .settlement (networkStatus x) (incomePlatform x)

def vehicleBorrowerValue (x : ConsumerLender) : AnnualPayerResult :=
  .automobile (vehicleStatement x) (autoTax x)

theorem separated_reporting_years :
    ReturnsData.basic (payerAggregate {reason := .services,dollars := 600}) ∧
    !ReturnsData.basic (payerAggregate {reason := .services,dollars := 600,year := 2026}) := by decide +kernel
theorem driver_at_two_hundred :
    !(networkStatus networkService).federallyRequired ∧
    (networkStatus networkService).stateRequired = some true := by decide +kernel
def businessPayeeRows (x : PayerWork) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let s := payeeStatus "6041" x
  let required := s.any (·.federallyRequired)
  let amount := val required x.dollars
  let r := x.reason

  List.flatten
    [[[amount],
      [ok x.foreignCollection]],
     List.replicate 3 [ok required],
     [[amount],
      [val required x.nonEmployeeTips],
      [val required x.overtime],
      [day (s.bind (·.statementDue))],
      [ok (r == .tips6053)],
      [ok (r == .fsa || r == .hra)],
      [ok (r == .fsa)],
      [ok (r == .hra)],
      [ok (r == .deferred || r == .include409A)],
      [val (r == .deferred) x.dollars],
      [val (r == .include409A) x.dollars]],
     List.replicate 4 [checkIf (x.year > 2026) "Confirm annually adjusted minimum"]]

def directServiceRows (x : PayerWork) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let s := payeeStatus "6041A" x
  let required := s.any (·.federallyRequired)
  let r := x.reason
  let t := buyerSales x
  let government := x.payor != .ordinary

  List.flatten
    [[[ok (!t && servicePayor x)],
      [ok (!t && servicePayor x)],
      [val (required && !t) x.dollars],
      [val (required && !t) x.dollars],
      [ok (t && payerEligible x)],
      [ok (t && payerEligible x)],
      [val (required && t) x.dollars],
      [val (required && t) x.dollars],
      [ok (t && payerEligible x)],
      [ok (r == .buySell)],
      [ok (r == .deposit)],
      [ok x.otherRequiredStatement]],
     List.replicate 4 [ok government],
     [[ok (x.payor == .federalCorporate)],
      [ok (x.payor == .fedExempt6050M || x.payor == .otherExempt)],
      [ok (x.payor == .fedExempt6050M)],
      [ok (x.payor == .otherExempt)],
      [ok required],
      [ok required],
      [val (required && !t) x.dollars],
      [val (required && !t) x.nonEmployeeTips],
      [day (s.bind (·.statementDue))],
      [ok required],
      [ok required]]]

def networkSalesRows (x : NetworkRecord) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let n := coveredPlatform x
  let required := ReturnsData.federalK n
  let active := n.belongsToCoveredNetwork
  let card := active && n.cardNotThirdParty
  let network := active && !n.cardNotThirdParty

  List.flatten
    [[[ok required],
      [ok required],
      [val required n.reportableGrossDollars],
      [val (required && !card) x.cashTips],
      [ok required],
      [ok active],
      [ok active],
      [ok card],
      [ok network],
      [ok card],
      [ok network],
      [ok active]],
     List.replicate 3 [traceIf x.intermediary "Payee upstream and settlement entity downstream"],
     [[ok x.facilitator],
      [ok active],
      [ok active],
      [ok card],
      [ok network],
      [ok active],
      [ok active],
      [ok card],
      [ok network],
      [ok x.foreignAddressExcluded],
      [ok x.government]],
     List.replicate 5 [ok card],
     List.replicate 7 [ok network],
     [[ok card],
      [ok (network && required)],
      [val (network && n.reportableGrossDollars > 20000) n.reportableGrossDollars],
      [countIf (network && n.count > 200) n.count],
      [ok required],
      [ok required],
      [val required n.reportableGrossDollars, val (required && network) x.cashTips],
      [day (networkStatus x).statementDue],
      [ok (networkStatus x).transitionAvailable]]]

def vehicleBorrowerRows (x : ConsumerLender) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let st := vehicleStatement x
  let req := st.federallyRequired

  List.flatten
    [[[ok x.business],
      [ok x.business],
      [val req x.interest]],
     List.replicate 5 [ok req],
     [[val req x.interest],
      [val req x.principal],
      [dateIf req x.origin]],
     List.replicate 4 [ok req],
     [[val req x.interest],
      [day st.statementDue]],
     List.replicate 3 [ok (yearLender x).fromIndividualOnSpecifiedLoan],
     [[ok st.transitionAvailable],
      [ok (!Interest.carYears x.year)]]]

inductive PayerDocumentsQuestion where
  | businessPayee (facts : PayerWork)
  | directService (facts : PayerWork)
  | networkSales (facts : NetworkRecord)
  | vehicleBorrower (facts : ConsumerLender)
  deriving Repr, ToJson, FromJson

def payerDocumentsPlan : PayerDocumentsQuestion → Plan TradeEffect
  | .businessPayee x => ⟨"US:6041",businessPayeeRows x⟩
  | .directService x => ⟨"US:6041A",directServiceRows x⟩
  | .networkSales x => ⟨"US:6050W",networkSalesRows x⟩
  | .vehicleBorrower x => ⟨"US:6050AA",vehicleBorrowerRows x⟩

abbrev payerDocumentsRule := readPlan payerDocumentsPlan
theorem payerDocuments_cases (k : String) (x : PayerDocumentsQuestion) (v : Judgments TradeEffect) :
    resolve (payerDocumentsRule k) x = some v ↔ permits (payerDocumentsRule k) x v :=
  prescribed_effect _ _ _

def payerDocumentsAnswer (x : PayerDocumentsQuestion) :=
  some (match x with
    | .businessPayee q => businessPayeeValue q
    | .directService q => directServiceValue q
    | .networkSales q => networkSalesValue q
    | .vehicleBorrower q => vehicleBorrowerValue q)

def payerDocumentsCalcRule (k : String) (x : PayerDocumentsQuestion) : Option (Resolution AnnualPayerResult) := do
  let ok : Bool := match x with
    | .businessPayee _ => k == "US:6041"
    | .directService _ => k == "US:6041A"
    | .networkSales _ => k == "US:6050W"
    | .vehicleBorrower _ => k == "US:6050AA"
  guard ok
  let r ← payerDocumentsAnswer x
  return .onlyWhen true r r

theorem payerDocumentsCalc_exact (k : String) (x : PayerDocumentsQuestion) (r : AnnualPayerResult) :
    resolve (payerDocumentsCalcRule k) x = some r ↔ permits (payerDocumentsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
