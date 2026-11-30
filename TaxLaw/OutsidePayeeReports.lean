import TaxLaw.MarketEntries
import TaxLaw.AnnualNotice
import TaxLaw.StatementThresholds

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
namespace IncomeCopy
deriving instance Repr,ToJson,FromJson for ReturnsData.SecuredLoan,ReturnsData.Agency
end IncomeCopy
inductive AwardCategory where
  | unemployment | energy | stateTaxRefund | social | railFirst | railAdditional | carePolicy | acceleratedBenefit | eligibleCharge | fishOther | fishCashResale | uncovered
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FederalAwarding where
  | executive | military | postal | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EducationService where
  | institution | insuredReimbursements | borrowerInterest | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CharitableHolder where
  | public170 | foreignExempt | estateOrGift | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure CopyYear where
  year : Nat := 2025
  ftb : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
structure LetterAmount where
  kind : AwardCategory
  paid : Nat
  adjustment : Nat := 0
  reductions : Nat := 0
  regular : Bool := false
  unitemized : Bool := false
  prescribed : Bool := true
  filing : CopyYear := {}
  deriving Repr,ToJson,FromJson
structure SecurityReturn where
  lender : ReturnsData.SecuredLoan
  indebtedness : Nat
  satisfied : Nat
  market : Nat
  government : Bool
  otherTransferDeemed : Bool
  filing : CopyYear
  deriving Repr, ToJson, FromJson
structure PartExchange where
  hotAsset : Bool
  exempt : Bool
  notified : Bool
  filing : CopyYear
  deriving Repr, ToJson, FromJson

structure FederalContract where
  contractFacts : ReturnsData.Agency
  unit : FederalAwarding
  subcontract : Bool
  classified : Bool
  writtenInterference : Bool
  requestedPerson : Bool
  filing : CopyYear
  deriving Repr, ToJson, FromJson

structure EducationPayee where
  kind : EducationService
  eligible : Bool
  firstReceiving : Bool
  government : Bool
  total : Nat
  aid : Nat
  earlierAdjustments : Nat
  filing : CopyYear
  deriving Repr, ToJson, FromJson

structure InsuranceHolder where
  acquisition : Date
  kind : CharitableHolder
  pool : Bool
  qualifyingContract : Bool
  independentInsurable : Bool
  solelyNamed : Bool
  solelyTrust : Bool
  doneesFree : Bool
  trusteeLimited : Bool
  filing : CopyYear
  deriving Repr, ToJson, FromJson

def receivedCollateral (x : SecurityReturn) : ReturnsData.SecuredLoan :=
  {x.lender with coveredLoanInBusiness := x.government || x.lender.coveredLoanInBusiness,
                 reasonToKnowAbandonment := x.otherTransferDeemed || x.lender.reasonToKnowAbandonment}
def protectedContract (x : FederalContract) := x.classified || x.writtenInterference
def exemptPool (x : InsuranceHolder) :=
  x.independentInsurable || x.solelyNamed || (x.solelyTrust && (x.doneesFree || x.trusteeLimited))
def insurerObligation (x : InsuranceHolder) :=
  x.acquisition.valid && 20060817 < x.acquisition.stamp && x.acquisition.stamp ≤ 20080817 &&
    x.pool && x.qualifyingContract && x.kind != .none && !exemptPool x

structure LetterEffect where
  federalReturn : Bool
  recipientStatementBy : Option Date
  alternateAction : Bool
  amounts : List Nat
  duplicateInCalifornia : Bool
  deriving Repr,DecidableEq,ToJson
def payeeLetter (codeNo : String) (y : CopyYear) (need copy alternate : Bool) (amounts : List Nat) : LetterEffect :=
  ⟨need,if need && copy then annualStatements y.year y.closed else none,alternate,
    if need then amounts else [],stateCopy codeNo need false false false y.ftb⟩
def letterFacts (kind : AwardCategory) (n : Nat) : LetterAmount :=
  {kind,paid := n}

def benefitUnemploymentValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050B" x.filing (x.kind == .unemployment && x.paid ≥ 10) true false [x.paid]

def energyProgramReturnValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050D" x.filing (x.kind == .energy && x.prescribed) false false [x.paid]

def incomeTaxRefundValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050E" x.filing (x.kind == .stateTaxRefund && (ReturnsData.localRefund x.paid x.unitemized).1) (!x.unitemized) false [x.paid]

def socialPayStatementValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050F" x.filing (x.kind == .social || x.kind == .railFirst) true false [x.paid,x.adjustment,x.reductions]

def additionalRailAmountsValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050G" x.filing (x.kind == .railAdditional) true false [x.paid,x.adjustment]

def careBenefitsLetterValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050Q" x.filing (x.kind == .carePolicy || x.kind == .acceleratedBenefit) true false [x.paid]

def purchasesForResaleValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050R" x.filing (x.kind == .fishCashResale && x.paid ≥ 600) true false [x.paid]

def chargedCareCombinationValue (x : LetterAmount) : LetterEffect :=
  payeeLetter "6050U" x.filing (x.kind == .eligibleCharge) true false [x.paid,x.adjustment]

def collateralTakenValue (x : SecurityReturn) : LetterEffect :=
  payeeLetter "6050J" x.filing (ReturnsData.reportLoan (receivedCollateral x)) true false
    [x.indebtedness,x.satisfied,x.market]

def exchangeNoticeValue (x : PartExchange) : LetterEffect :=
  payeeLetter "6050K" x.filing (!x.exempt && x.hotAsset && x.notified) true
    (!x.exempt && x.hotAsset && !x.notified) []

def federalContractNoticeValue (x : FederalContract) : LetterEffect :=
  let signed := x.unit != .none && ReturnsData.contract x.contractFacts
  payeeLetter "6050M" x.filing (signed && !protectedContract x) false
    (x.unit != .none && protectedContract x && x.requestedPerson) [x.contractFacts.value]

def studentPaymentsValue (x : EducationPayee) : LetterEffect :=
  let report := x.eligible && x.firstReceiving && x.kind != .other &&
    (x.kind != .borrowerInterest || x.total ≥ 600)
  payeeLetter "6050S" x.filing report true false [x.total,x.aid,x.earlierAdjustments]

def acquisitionPoolValue (x : InsuranceHolder) : LetterEffect :=
  payeeLetter "6050V" x.filing (insurerObligation x) false false []

theorem itemizing_affects_statement :
    let f := incomeTaxRefundValue {kind := .stateTaxRefund,paid := 10,unitemized := true}
    f.federalReturn && f.recipientStatementBy.isNone := by decide +kernel
theorem partnership_notice_first :
    (exchangeNoticeValue ⟨true,false,false,{}⟩).alternateAction ∧
    !(exchangeNoticeValue ⟨true,false,false,{}⟩).federalReturn := by decide +kernel
def benefitUnemploymentRows (x : LetterAmount) : TradeRows :=
  let v := benefitUnemploymentValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [List.replicate 4 [money],
     [[date]],
     List.replicate 3 [ok (x.kind == .unemployment)]]

def energyProgramReturnRows (x : LetterAmount) : TradeRows :=
  let v := energyProgramReturnValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let needed := v.federalReturn
  let money := val needed x.paid

  [[money],
   [ok needed]]

def incomeTaxRefundRows (x : LetterAmount) : TradeRows :=
  let v := incomeTaxRefundValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [[[money]],
     List.replicate 3 [ok needed],
     [[date, ok x.unitemized],
      [ok needed]]]

def socialPayStatementRows (x : LetterAmount) : TradeRows :=
  let v := socialPayStatementValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [List.replicate 3 [money],
     [[val needed x.adjustment],
      [val needed x.reductions]],
     List.replicate 4 [money],
     [[date],
      [ok needed],
      [ok needed],
      [ok (x.kind == .social)],
      [ok (x.kind == .railFirst)],
      [ok needed]]]

def additionalRailAmountsRows (x : LetterAmount) : TradeRows :=
  let v := additionalRailAmountsValue x
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [[[money],
      [money],
      [val needed x.adjustment]],
     List.replicate 5 [money],
     [[date]]]

def careBenefitsLetterRows (x : LetterAmount) : TradeRows :=
  let v := careBenefitsLetterValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [[[money],
      [money],
      [ok (needed && x.regular)]],
     List.replicate 5 [money],
     [[date],
      [ok needed],
      [ok (x.kind == .carePolicy)],
      [ok (x.kind == .acceleratedBenefit)]]]

def purchasesForResaleRows (x : LetterAmount) : TradeRows :=
  let v := purchasesForResaleValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [[[money],
      [ok (x.kind == .fishCashResale || x.kind == .fishOther)]],
     List.replicate 11 [money],
     [[date],
      [ok (x.kind == .fishCashResale || x.kind == .fishOther)],
      [ok (x.kind == .fishCashResale)],
      [ok (x.kind == .fishCashResale || x.kind == .fishOther)]]]

def chargedCareCombinationRows (x : LetterAmount) : TradeRows :=
  let v := chargedCareCombinationValue x
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let money := val needed x.paid
  let date := day v.recipientStatementBy

  List.flatten
    [[[money],
      [money],
      [val needed x.adjustment]],
     List.replicate 4 [money],
     [[date]]]

def collateralTakenRows (x : SecurityReturn) : TradeRows :=
  let v := collateralTakenValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let date := day v.recipientStatementBy
  let b := receivedCollateral x

  List.flatten
    [[[ok b.coveredLoanInBusiness],
      [ok b.acquiredInterestInSatisfaction],
      [ok b.reasonToKnowAbandonment],
      [ok needed],
      [ok (b.loanToIndividualSecuredByTangiblePersonal && !b.useInvestmentOrBusiness)]],
     List.replicate 4 [ok needed],
     [[val needed x.market],
      [ok b.acquiredInterestInSatisfaction],
      [val needed x.indebtedness],
      [val needed x.satisfied],
      [ok b.reasonToKnowAbandonment],
      [ok needed],
      [ok needed]],
     List.replicate 4 [ok x.government],
     [[date],
      [ok x.otherTransferDeemed]]]

def exchangeNoticeRows (x : PartExchange) : TradeRows :=
  let v := exchangeNoticeValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let date := day v.recipientStatementBy

  List.flatten
    [List.replicate 7 [ok needed],
     [[date],
      [ok v.alternateAction],
      [ok (!x.notified)]]]

def federalContractNoticeRows (x : FederalContract) : TradeRows :=
  let v := federalContractNoticeValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let needed := v.federalReturn
  let other := x.contractFacts.licenseOrSubcontractAdministrativelyIncluded

  List.flatten
    [List.replicate 3 [val needed x.contractFacts.value],
     [[ok (x.unit != .none)],
      [ok (x.unit == .executive)],
      [ok (x.unit == .military)],
      [ok (x.unit == .postal)],
      [ok other],
      [ok (other && !x.subcontract)],
      [ok (other && x.subcontract)],
      [val true x.contractFacts.classMinimum],
      [ok (protectedContract x)]],
     List.replicate 3 [ok v.alternateAction],
     [[ok (protectedContract x)],
      [ok x.classified],
      [ok x.writtenInterference]]]

def studentPaymentsRows (x : EducationPayee) : TradeRows :=
  let v := studentPaymentsValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := v.federalReturn
  let date := day v.recipientStatementBy
  let school := x.kind == .institution

  List.flatten
    [[[ok needed],
      [val (needed && school) x.total],
      [val (needed && x.kind == .insuredReimbursements) x.total],
      [val (needed && x.kind == .borrowerInterest) x.total]],
     List.replicate 5 [ok needed],
     [[val (needed && school) x.total],
      [val (needed && x.kind == .insuredReimbursements) x.total],
      [ok needed],
      [val (needed && school) x.total],
      [val (needed && school) x.aid],
      [val (needed && school) x.earlierAdjustments],
      [val (needed && x.kind == .insuredReimbursements) x.total],
      [val (needed && x.kind == .borrowerInterest) x.total],
      [ok needed],
      [ok needed]],
     List.replicate 3 [ok x.government],
     List.replicate 3 [ok needed],
     [[date],
      [ok x.eligible],
      [ok x.firstReceiving],
      [ok x.eligible]]]

def acquisitionPoolRows (x : InsuranceHolder) : TradeRows :=
  let v := acquisitionPoolValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let needed := v.federalReturn

  List.flatten
    [List.replicate 7 [ok needed],
     [[ok x.pool],
      [ok x.qualifyingContract],
      [ok (exemptPool x)],
      [ok x.independentInsurable],
      [ok x.solelyNamed],
      [ok x.solelyTrust],
      [ok x.doneesFree],
      [ok x.trusteeLimited],
      [ok (x.kind != .none)],
      [ok (x.kind == .public170)],
      [ok (x.kind == .foreignExempt)],
      [ok (x.kind == .estateOrGift)],
      [dateIf (x.acquisition.stamp > 20080817) ⟨2008,8,17⟩]]]

inductive SpecialNoticesQuestion where
  | benefitUnemployment (facts : LetterAmount)
  | energyProgramReturn (facts : LetterAmount)
  | incomeTaxRefund (facts : LetterAmount)
  | socialPayStatement (facts : LetterAmount)
  | additionalRailAmounts (facts : LetterAmount)
  | careBenefitsLetter (facts : LetterAmount)
  | purchasesForResale (facts : LetterAmount)
  | chargedCareCombination (facts : LetterAmount)
  | collateralTaken (facts : SecurityReturn)
  | exchangeNotice (facts : PartExchange)
  | federalContractNotice (facts : FederalContract)
  | studentPayments (facts : EducationPayee)
  | acquisitionPool (facts : InsuranceHolder)
  deriving Repr, ToJson, FromJson

def specialNoticesPlan : SpecialNoticesQuestion → Plan TradeEffect
  | .benefitUnemployment x => ⟨"US:6050B",benefitUnemploymentRows x⟩
  | .energyProgramReturn x => ⟨"US:6050D",energyProgramReturnRows x⟩
  | .incomeTaxRefund x => ⟨"US:6050E",incomeTaxRefundRows x⟩
  | .socialPayStatement x => ⟨"US:6050F",socialPayStatementRows x⟩
  | .additionalRailAmounts x => ⟨"US:6050G",additionalRailAmountsRows x⟩
  | .careBenefitsLetter x => ⟨"US:6050Q",careBenefitsLetterRows x⟩
  | .purchasesForResale x => ⟨"US:6050R",purchasesForResaleRows x⟩
  | .chargedCareCombination x => ⟨"US:6050U",chargedCareCombinationRows x⟩
  | .collateralTaken x => ⟨"US:6050J",collateralTakenRows x⟩
  | .exchangeNotice x => ⟨"US:6050K",exchangeNoticeRows x⟩
  | .federalContractNotice x => ⟨"US:6050M",federalContractNoticeRows x⟩
  | .studentPayments x => ⟨"US:6050S",studentPaymentsRows x⟩
  | .acquisitionPool x => ⟨"US:6050V",acquisitionPoolRows x⟩

abbrev specialNoticesRule := readPlan specialNoticesPlan
theorem specialNotices_cases (k : String) (x : SpecialNoticesQuestion) (v : Judgments TradeEffect) :
    resolve (specialNoticesRule k) x = some v ↔ permits (specialNoticesRule k) x v :=
  prescribed_effect _ _ _

def specialNoticesAnswer (x : SpecialNoticesQuestion) :=
  some (match x with
    | .benefitUnemployment q => benefitUnemploymentValue q
    | .energyProgramReturn q => energyProgramReturnValue q
    | .incomeTaxRefund q => incomeTaxRefundValue q
    | .socialPayStatement q => socialPayStatementValue q
    | .additionalRailAmounts q => additionalRailAmountsValue q
    | .careBenefitsLetter q => careBenefitsLetterValue q
    | .purchasesForResale q => purchasesForResaleValue q
    | .chargedCareCombination q => chargedCareCombinationValue q
    | .collateralTaken q => collateralTakenValue q
    | .exchangeNotice q => exchangeNoticeValue q
    | .federalContractNotice q => federalContractNoticeValue q
    | .studentPayments q => studentPaymentsValue q
    | .acquisitionPool q => acquisitionPoolValue q)

def specialNoticesCalcRule (k : String) (x : SpecialNoticesQuestion) : Option (Resolution LetterEffect) := do
  let ok : Bool := match x with
    | .benefitUnemployment _ => k == "US:6050B"
    | .energyProgramReturn _ => k == "US:6050D"
    | .incomeTaxRefund _ => k == "US:6050E"
    | .socialPayStatement _ => k == "US:6050F"
    | .additionalRailAmounts _ => k == "US:6050G"
    | .careBenefitsLetter _ => k == "US:6050Q"
    | .purchasesForResale _ => k == "US:6050R"
    | .chargedCareCombination _ => k == "US:6050U"
    | .collateralTaken _ => k == "US:6050J"
    | .exchangeNotice _ => k == "US:6050K"
    | .federalContractNotice _ => k == "US:6050M"
    | .studentPayments _ => k == "US:6050S"
    | .acquisitionPool _ => k == "US:6050V"
  guard ok
  let r ← specialNoticesAnswer x
  return .onlyWhen true r r

theorem specialNoticesCalc_exact (k : String) (x : SpecialNoticesQuestion) (r : LetterEffect) :
    resolve (specialNoticesCalcRule k) x = some r ↔ permits (specialNoticesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
