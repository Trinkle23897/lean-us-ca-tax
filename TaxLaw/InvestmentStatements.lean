import TaxLaw.MarketEntries
import TaxLaw.StatementThresholds

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive YieldRecipient where
  | corporation | exemptOrIRA | federal | state | foreignGov | international | centralBank | dealer | reit | registeredFund | commonTrust | charitableRemainder | otherCharity | ordinary
  deriving Repr, DecidableEq, ToJson, FromJson

inductive InterestPaper where
  | registered | publicOffer | bank | mutual | insurance | broker | investment | prescribed | regularRemic | credit54 | credit54A | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OffshorePayor where
  | foreignSource | foreignGovernment | foreignBank | foreignFirm | exemptFirm | foreignGroup | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive YieldWithheld where
  | chapter3 | foreignAmount | exempt1441 | discount | bankNonresident | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DebtDischarger where
  | agency | regulated | federalAffiliated | supervisedSub | substantialOther | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HousingPay where
  | securedReal | cooperative | publicInsurance | privateInsurance | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure PassivePayment where
  gross : Nat
  paper : InterestPaper := .registered
  year : Nat := 2025
  nominee : Bool := false
  government : Bool := false
  dividendPortion : Option Nat := none
  dividendSubstitute : Bool := false
  earningsRequested : Bool := false
  underMinimumOrdered : Bool := false
  dividendForeignException : Bool := false
  recipient : YieldRecipient := .ordinary
  offshore : OffshorePayor := .none
  withheld : YieldWithheld := .none
  americanTransmission : Bool := false
  shortCorporateBond : Bool := false
  naturalPersonSeller : Bool := false
  amortizes1272a6 : Bool := false
  interposedInstitution : Bool := false
  transactional : Bool := false
  accruedOID : Nat := 0
  maturityOID : Nat := 0
  prior1983Bearer : Bool := false
  maturityRule : Bool := false
  regulatoryOverride : Option Bool := none
  nontaxable : Bool := false
  ftbCopy : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def claimExceptionsReversed (x : PassivePayment) :=
  [InterestPaper.regularRemic,.credit54,.credit54A].contains x.paper || x.amortizes1272a6
def recipientSkip (s : ReturnsData.Source) (x : PassivePayment) :=
  let r := x.recipient
  if s == .royalty then
    [YieldRecipient.corporation,.exemptOrIRA,.federal,.state,.foreignGov,.international].contains r
  else r != .ordinary && !(s == .interest && claimExceptionsReversed x &&
    [YieldRecipient.corporation,.dealer,.reit,.registeredFund,.commonTrust,.charitableRemainder].contains r)
def passiveCounted (s : ReturnsData.Source) (x : PassivePayment) :=
  let Excluded :=
    if s == .interest then x.paper == .other || x.withheld != .none ||
      (x.offshore != .none && !x.americanTransmission) || x.shortCorporateBond || x.naturalPersonSeller
    else s == .dividend && x.dividendForeignException
  x.regulatoryOverride.getD (!Excluded && !recipientSkip s x)
def oidReporting (x : PassivePayment) :=
  if x.maturityRule || x.prior1983Bearer then x.maturityOID else x.accruedOID
def sectionReport (s : ReturnsData.Source) (y n : Nat) (eligible ordered exemptState ftb : Bool)
    (closed : List Date) : AnnualPayee :=
  let q : ReturnsData.Aggregate := ⟨s,y,eligible,n,false,ordered⟩
  let need := ReturnsData.basic q
  ⟨need,some (stateCopy (ReturnsData.parent s) need false false exemptState ftb),
    if need then annualStatements y closed else none,n,false⟩
def passiveStatement (s : ReturnsData.Source) (x : PassivePayment) :=
  let gross := if s == .dividend then min x.gross (x.dividendPortion.getD x.gross)
    else if s == .interest then x.gross+oidReporting x else x.gross
  sectionReport s x.year gross (passiveCounted s x) x.underMinimumOrdered
    (s == .interest && x.nontaxable) x.ftbCopy x.closed

structure MortgageRecipient where
  fromIndividual : Bool
  year : Nat
  instrument : HousingPay
  business : Bool
  amount : Nat
  points : Nat := 0
  openingPrincipal : Nat := 0
  originated : Option Date := none
  governmental : Bool := false
  insurancePrescribed : Bool := false
  firstReceiver : Bool := true
  ftbCopy : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def insuredInterest (x : MortgageRecipient) :=
  x.instrument == .publicInsurance || x.instrument == .privateInsurance
def mortgageStanding (x : MortgageRecipient) :=
  x.fromIndividual && x.firstReceiver && (x.business || x.governmental || x.instrument == .cooperative) &&
    x.instrument != .other && (!insuredInterest x || x.insurancePrescribed)
def reportMortgages (x : MortgageRecipient) :=
  let n := x.amount+(if insuredInterest x then 0 else x.points)
  sectionReport .mortgageInterest x.year n (mortgageStanding x) false false x.ftbCopy x.closed
structure CancelledBalance where
  institution : DebtDischarger
  discharge : Date
  amount : Nat
  substituteData : Bool
  ftbCopy : Bool
  closed : List Date
  deriving Repr,ToJson,FromJson
def cancellationReport (x : CancelledBalance) :=
  sectionReport .discharged x.discharge.year x.amount (x.institution != .none && x.discharge.valid)
    false false x.ftbCopy x.closed
def sixHundredMortgage : MortgageRecipient :=
  {fromIndividual := true, year := 2025, instrument := .securedReal, business := true,amount := 570,points := 30}
def tenRemic : PassivePayment := {gross := 7,accruedOID := 3,recipient := .corporation,paper := .regularRemic}

def dividendReportsValue (x : PassivePayment) : AnnualPayee :=
  passiveStatement .dividend x

def interestReportsValue (x : PassivePayment) : AnnualPayee :=
  passiveStatement .interest x

def royaltyReportsValue (x : PassivePayment) : AnnualPayee :=
  passiveStatement .royalty x

def mortgageReportsValue (x : MortgageRecipient) : AnnualPayee :=
  reportMortgages x

def dischargeReportValue (x : CancelledBalance) : AnnualPayee :=
  cancellationReport x

theorem remic_payee_exception :
    (passiveStatement .interest tenRemic).federallyRequired ∧
    !(passiveStatement .interest {tenRemic with paper := .registered}).federallyRequired := by decide +kernel
theorem mortgage_points_help_qualify :
    (reportMortgages sixHundredMortgage).federallyRequired ∧
    !(reportMortgages {sixHundredMortgage with points := 29}).federallyRequired := by decide +kernel
def dividendReportsRows (x : PassivePayment) : TradeRows :=
  let v := dividendReportsValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let ask := v.federallyRequired
  let due := val ask v.amount

  List.flatten
    [[[due],
      [val (ask && !x.nominee) v.amount],
      [val (ask && x.nominee) v.amount],
      [due],
      [ok (v.amount < 10 && ask)],
      [ok (!x.dividendSubstitute)],
      [ok (!x.dividendSubstitute)],
      [ok x.dividendSubstitute],
      [ok (!passiveCounted .dividend x)]],
     List.replicate 3 [ok x.dividendForeignException],
     [[ok (recipientSkip .dividend x)],
      [val x.dividendPortion.isNone x.gross]],
     List.replicate 3 [due],
     [[day v.statementDue]],
     List.replicate 4 [ok x.earningsRequested]]

def interestReportsRows (x : PassivePayment) : TradeRows :=
  let v := interestReportsValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let ask := v.federallyRequired
  let due := val ask v.amount
  let mature := x.prior1983Bearer || x.maturityRule
  let paper (t : InterestPaper) := ok (x.paper == t)
  let payee (t : YieldRecipient) := ok (x.recipient == t)

  List.flatten
    [[[due],
      [val (ask && !x.nominee) v.amount],
      [val (ask && x.nominee) v.amount],
      [due],
      [ok (passiveCounted .interest x)],
      [ok (x.paper == .registered || x.paper == .publicOffer)],
      [paper .registered],
      [paper .publicOffer],
      [ok x.shortCorporateBond],
      [paper .bank],
      [paper .mutual],
      [paper .insurance],
      [paper .broker],
      [paper .investment],
      [paper .prescribed],
      [ok (!passiveCounted .interest x)],
      [ok x.naturalPersonSeller],
      [ok x.regulatoryOverride.isSome],
      [ok (recipientSkip .interest x)],
      [ok (x.withheld != .none)],
      [ok (x.offshore != .none)],
      [ok (x.offshore == .foreignGovernment)],
      [ok (x.offshore == .foreignBank)],
      [ok (x.offshore == .foreignFirm)],
      [ok (x.offshore == .exemptFirm)],
      [ok (x.offshore == .foreignGroup)]],
     List.replicate 4 [ok x.americanTransmission],
     [[ok (recipientSkip .interest x)],
      [payee .corporation],
      [payee .exemptOrIRA],
      [payee .federal],
      [payee .state],
      [payee .foreignGov],
      [payee .international],
      [payee .centralBank],
      [payee .dealer],
      [payee .reit],
      [payee .registeredFund],
      [payee .commonTrust],
      [ok (x.recipient == .charitableRemainder || x.recipient == .otherCharity)],
      [payee .charitableRemainder],
      [payee .otherCharity],
      [ok (x.withheld != .none)],
      [ok (x.withheld == .chapter3)],
      [ok (x.withheld != .none && x.withheld != .chapter3)],
      [ok (x.withheld == .foreignAmount)],
      [ok (x.withheld == .exempt1441)],
      [ok (x.withheld == .discount)],
      [ok (x.withheld == .bankNonresident)]],
     List.replicate 4 [due],
     [[day v.statementDue],
      [due],
      [ok ask],
      [ok x.government],
      [ok ask],
      [ok x.government]],
     List.replicate 3 [ok x.interposedInstitution],
     List.replicate 4 [ok x.transactional],
     [[day (if x.transactional then v.statementDue else none)],
      [day (if x.transactional then v.statementDue else none)],
      [val ask (oidReporting x)],
      [val (!mature) x.accruedOID],
      [val mature x.maturityOID],
      [ok x.prior1983Bearer],
      [val ask (oidReporting x)],
      [paper .regularRemic]],
     List.replicate 3 [ok (x.amortizes1272a6 || x.paper == .regularRemic)],
     List.replicate 3 [paper .credit54],
     List.replicate 3 [paper .credit54A]]

def royaltyReportsRows (x : PassivePayment) : TradeRows :=
  let v := royaltyReportsValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let ask := v.federallyRequired
  let due := val ask v.amount

  List.flatten
    [[[due],
      [val (ask && !x.nominee) v.amount],
      [val (ask && x.nominee) v.amount]],
     List.replicate 4 [due],
     [[day v.statementDue],
      [ok (recipientSkip .royalty x)]]]

def mortgageReportsRows (x : MortgageRecipient) : TradeRows :=
  let v := mortgageReportsValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let ask := v.federallyRequired
  let ins := insuredInterest x
  let reg := ask && !ins
  let mortgage := val reg v.amount

  List.flatten
    [[[mortgage],
      [ok (x.business || x.governmental)]],
     List.replicate 6 [mortgage],
     [[val reg x.amount],
      [val reg x.points],
      [val reg x.openingPrincipal],
      [day x.originated],
      [mortgage],
      [mortgage]],
     List.replicate 5 [ok x.governmental],
     List.replicate 3 [mortgage],
     [[day (if reg then v.statementDue else none)],
      [ok (x.instrument == .securedReal)],
      [ok x.firstReceiver],
      [val (x.instrument == .cooperative) x.amount],
      [val (ask && ins) v.amount],
      [day (if ins then v.statementDue else none)],
      [ok ins],
      [ok x.governmental],
      [ok ins],
      [ok (x.instrument == .publicInsurance)],
      [ok (x.instrument == .privateInsurance)]]]

def dischargeReportRows (x : CancelledBalance) : TradeRows :=
  let v := dischargeReportValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let ask := v.federallyRequired
  let due := val ask v.amount
  let typeOfDebt (i : DebtDischarger) := ok (x.institution == i)

  List.flatten
    [[[due],
      [due],
      [due, dateIf ask x.discharge],
      [due],
      [ok (v.amount < 600)],
      [ok (x.institution != .none)],
      [ok (x.institution != .none)],
      [typeOfDebt .agency],
      [ok (x.institution != .none && x.institution != .agency)],
      [ok (x.institution != .none && x.institution != .agency)],
      [typeOfDebt .regulated],
      [typeOfDebt .federalAffiliated],
      [typeOfDebt .supervisedSub],
      [typeOfDebt .substantialOther],
      [ok (x.institution == .agency || x.institution == .federalAffiliated)]],
     List.replicate 3 [due],
     [[day v.statementDue],
      [ok (ask && x.institution == .agency && x.substituteData)]]]

inductive YieldDocumentsQuestion where
  | dividendReports (facts : PassivePayment)
  | interestReports (facts : PassivePayment)
  | royaltyReports (facts : PassivePayment)
  | mortgageReports (facts : MortgageRecipient)
  | dischargeReport (facts : CancelledBalance)
  deriving Repr, ToJson, FromJson

def yieldDocumentsPlan : YieldDocumentsQuestion → Plan TradeEffect
  | .dividendReports x => ⟨"US:6042",dividendReportsRows x⟩
  | .interestReports x => ⟨"US:6049",interestReportsRows x⟩
  | .royaltyReports x => ⟨"US:6050N",royaltyReportsRows x⟩
  | .mortgageReports x => ⟨"US:6050H",mortgageReportsRows x⟩
  | .dischargeReport x => ⟨"US:6050P",dischargeReportRows x⟩

abbrev yieldDocumentsRule := readPlan yieldDocumentsPlan
theorem yieldDocuments_cases (k : String) (x : YieldDocumentsQuestion) (v : Judgments TradeEffect) :
    resolve (yieldDocumentsRule k) x = some v ↔ permits (yieldDocumentsRule k) x v :=
  prescribed_effect _ _ _

def yieldDocumentsAnswer (x : YieldDocumentsQuestion) :=
  some (match x with
    | .dividendReports q => dividendReportsValue q
    | .interestReports q => interestReportsValue q
    | .royaltyReports q => royaltyReportsValue q
    | .mortgageReports q => mortgageReportsValue q
    | .dischargeReport q => dischargeReportValue q)

def yieldDocumentsCalcRule (k : String) (x : YieldDocumentsQuestion) : Option (Resolution AnnualPayee) := do
  let ok : Bool := match x with
    | .dividendReports _ => k == "US:6042"
    | .interestReports _ => k == "US:6049"
    | .royaltyReports _ => k == "US:6050N"
    | .mortgageReports _ => k == "US:6050H"
    | .dischargeReport _ => k == "US:6050P"
  guard ok
  let r ← yieldDocumentsAnswer x
  return .onlyWhen true r r

theorem yieldDocumentsCalc_exact (k : String) (x : YieldDocumentsQuestion) (r : AnnualPayee) :
    resolve (yieldDocumentsCalcRule k) x = some r ↔ permits (yieldDocumentsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
