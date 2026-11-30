import TaxLaw.MarketEntries
import TaxLaw.DeathReporting
import TaxLaw.ClosingStatements
import TaxLaw.StatementThresholds
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive BrokerType where
  | dealer | barter | paidAgent | custodian | managesFarm | outside
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ClosingActor where
  | closer | lender | sellerBroker | buyerBroker | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BrokerFlow where
  | sale | shortClosed | optionEnds | substituteDividend | substituteInterest | otherSubstitute | residence | realProperty | attorney
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BasisPaper where
  | stock | average | reinvest | simpleDebt | complexDebt | commodity | digital | added | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BrokerBasis where
  event : Date
  paper : BasisPaper := .stock
  acquired : Date := ⟨2020,1,1⟩
  acquiredHere : Bool := false
  priorCoveredStatement : Bool := false
  laterRegulatoryDate : Option Date := none
  reinvestElection : Bool := false
  afterIdentificationOrAverageCost : Nat := 0
  identified : Bool := false
  washAdded : Nat := 0
  identicalHere : Bool := false
  qualifyingAccuracyException : Bool := false
  optionAcquiredHere : Option Date := none
  optionBasis : Int := 0
  optionProceeds : Int := 0
  longTerm : Bool := false
  sCorporation : Bool := false
  senderBroker : Bool := false
  otherSender : Bool := false
  receiverBroker : Bool := false
  transferWithoutSale : Bool := false
  transferRuleDeferred : Bool := false
  digitalTransferGuidanceApplies : Bool := false
  digitalIssuerGuidanceApplies : Bool := false
  affectedByIssuer : Bool := false
  change : Int := 0
  issuerWaivedWithPublicPosting : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def basisBegins (x : BrokerBasis) : Nat :=
  let start := match x.paper with
    | .stock => 20110101
    | .reinvest => if x.reinvestElection then 20110101 else 20120101
    | .average => 20120101 | .simpleDebt => 20140101
    | .complexDebt => 20160101 | .digital => 20260101
    | _ => 20130101
  max start ((x.laterRegulatoryDate.map (·.stamp)).getD 0)
def coveredAsset (x : BrokerBasis) :=
  x.acquired.valid && x.event.valid && x.acquired.stamp ≤ x.event.stamp && x.acquired.stamp ≥ basisBegins x &&
   x.paper != .other && (x.acquiredHere || (x.priorCoveredStatement && x.paper != .digital))
def optionAdjustment (x : BrokerBasis) :=
  coveredAsset x && x.optionAcquiredHere.any (fun d => d.valid && d.year ≥ 2013 && d.stamp ≤ x.event.stamp)
def brokerAssetBasis (x : BrokerBasis) :=
  (x.afterIdentificationOrAverageCost : Int)+(if x.identicalHere then x.washAdded else 0 : Nat)+
    (if optionAdjustment x then x.optionBasis else 0)
def transferredAsset (x : BrokerBasis) :=
  coveredAsset x && !x.transferRuleDeferred && (x.paper != .digital || x.digitalTransferGuidanceApplies) &&
    (x.senderBroker || x.otherSender) && x.receiverBroker
def externalTransfer (x : BrokerBasis) :=
  coveredAsset x && !x.transferRuleDeferred && x.senderBroker && !x.receiverBroker &&
    x.transferWithoutSale && x.paper == .digital && x.digitalTransferGuidanceApplies
def issuerRequired (x : BrokerBasis) :=
  x.event.valid && x.paper != .other && x.affectedByIssuer && !x.issuerWaivedWithPublicPosting &&
    (x.paper != .digital || x.digitalIssuerGuidanceApplies)
def routineBroker : BrokerBasis :=
  {event := ⟨2025,12,8⟩,acquiredHere := true,afterIdentificationOrAverageCost := 15000,
   senderBroker := true,receiverBroker := true,affectedByIssuer := true,change := -270}

structure TransactionNotice where
  broker : BrokerType
  flow : BrokerFlow
  lot : BrokerBasis
  gross : Nat
  otherwisePrescribed : Bool := true
  involved : List ClosingActor := []
  receivedWrittenAssurances : Bool := false
  marriageAssured : Bool := false
  purchaserTax : Nat := 0
  subsidized : Bool := false
  financingInformationRequired : Bool := false
  overlapFees : Nat := 0
  home : Option ReturnsData.Closing := none
  ftbCopy : Bool := false
  deriving Repr,ToJson,FromJson
def reportingCloser (x : TransactionNotice) :=
  [ClosingActor.closer,.lender,.sellerBroker,.buyerBroker,.other].find? (x.involved.contains ·)
def exemptHomeSale (x : TransactionNotice) :=
  x.flow == .residence && !(x.financingInformationRequired && x.subsidized) &&
    ReturnsData.exemptClosing x.gross x.receivedWrittenAssurances x.marriageAssured
def realFlow (x : TransactionNotice) := x.flow == .residence || x.flow == .realProperty
def brokerage (x : TransactionNotice) := x.broker != .managesFarm && x.broker != .outside
def regularBrokerSale (x : TransactionNotice) :=
  [BrokerFlow.sale,.shortClosed,.optionEnds].contains x.flow
def dueBroker (x : TransactionNotice) :=
  x.otherwisePrescribed && x.lot.event.valid &&
    (if realFlow x then (reportingCloser x).isSome && !exemptHomeSale x
     else if x.flow == .attorney then x.gross-x.overlapFees ≥ 600
     else brokerage x && (regularBrokerSale x || x.gross ≥ 10))
def adjustedGrossBroker (x : TransactionNotice) :=
  if x.flow == .attorney then Int.ofNat (x.gross-x.overlapFees)
  else (x.gross : Int)+(if regularBrokerSale x && optionAdjustment x.lot then x.lot.optionProceeds else 0)
def reportedBasis (x : TransactionNotice) :=
  if dueBroker x && regularBrokerSale x && coveredAsset x.lot then
    some (brokerAssetBasis x.lot,x.lot.longTerm) else none
def reportedHome (x : TransactionNotice) : Option ReturnsData.ClosedSale := do
  let h ← x.home
  guard (x.flow == .residence && h.sale.grossProceeds == x.gross &&
    h.timelyAcceptableWrittenPrincipalFullExclusionAndOtherAssurances == x.receivedWrittenAssurances &&
    h.marriageAssured == x.marriageAssured)
  (ReturnsData.legalClosing {h with caCopyOrdered := x.ftbCopy}).toOption
def propertyClosing : TransactionNotice :=
  {broker := .outside,flow := .residence,lot := routineBroker,gross := 250000,
   involved := [.sellerBroker,.closer],receivedWrittenAssurances := true,
   ftbCopy := true,home := some (ReturnsData.agentSale 250000 true)}
structure ExecutorBasis where
  estate : Succession.Filing
  due : Date
  otherFiler : Bool
  excepted : Bool
  previouslySupplied : Bool
  appraised : Nat
  actual : Option Date
  beneficiaryAcquired : Option Date
  adjusted : Option Date
  closed : List Date
  deriving Repr, ToJson, FromJson

structure CorporateResolution where
  event : Date
  dissolution : Bool
  liquidationsRequested : Bool
  priorExempt : Bool
  church : Bool
  released : Bool
  authorityChange : Bool
  substantial : Bool
  required : Bool
  nominee : Bool
  gainsRequired : Bool
  reportShifted : Bool
  cash : Nat
  noncash : Nat
  closed : List Date
  deriving Repr, ToJson, FromJson

def starts8971 (x : ExecutorBasis) :=
  if Succession.mandated x.estate || x.otherFiler then
    Returns.following (Succession.first8971 x.due (x.actual.getD x.due)) x.closed else none
def beneficiary8971 (x : ExecutorBasis) : Option Date := do
  let first ← starts8971 x
  let received ← x.beneficiaryAcquired
  guard (!x.excepted && !x.previouslySupplied)
  if first.stamp ≥ received.stamp then return first
  annualStatements received.year x.closed
def correction8971 (x : ExecutorBasis) : Option Date := do
  let day ← x.adjusted
  guard (x.previouslySupplied && (starts8971 x).isSome)
  Returns.following (California.Statute.plusDays 30 day) x.closed
def dissolutionNotice (x : CorporateResolution) :=
  if x.dissolution then Returns.following (California.Statute.plusDays 30 x.event) x.closed else none
def exemptOrgClosing (x : CorporateResolution) := x.priorExempt && !x.church && !x.released
def issuerResolution : CorporateResolution :=
  ⟨⟨2025,6,2⟩,true,true,false,false,false,true,false,true,false,true,false,10000,1000,[]⟩
inductive SaleReporting where
  | broker (need ftb : Bool) (gross : Int) (basis : Option (Int × Bool))
      (agent : Option ClosingActor) (statement : Option Date) (home : Option ReturnsData.ClosedSale)
  | transfer (byDate : Option Date) (outboundReply : Bool)
  | issuer (change : Int) (file copy : Option Date)
  | estate (due copy corrected : Option Date)
  | ref (source : String)
  | dissolve (due : Option Date) (payout liquidation change : Bool)
  | acquire (mandatory useAcquired notifyHolder : Bool) (value : Nat) (statement : Option Date)
  deriving Repr,DecidableEq,ToJson
def estateBasisCopyValue (x : ExecutorBasis) : SaleReporting :=
  .estate (starts8971 x) (beneficiary8971 x) (correction8971 x)

def fiduciaryReferencesValue (x : Fin 9) : SaleReporting :=
  .ref (["6212, 6901(g), and 6903","2204","905(c) and 2016","3402(f)(2), (3), (4), and (5)","6051","Repealed. Pub. L. 89–44, title III, § 305(b) , June 21, 1965 , 79 Stat. 148 ]","6805","6164","6411"][x.val]?.getD "")

def closingCorporationValue (x : CorporateResolution) : SaleReporting :=
  .dissolve (dissolutionNotice x) x.liquidationsRequested (exemptOrgClosing x)
    ((x.authorityChange || x.substantial) && x.required)

def brokerAmountsValue (x : TransactionNotice) : SaleReporting :=
  let a := dueBroker x
  .broker a (stateCopy "6045" a false false false x.ftbCopy)
    (adjustedGrossBroker x) (reportedBasis x) (if realFlow x then reportingCloser x else none)
    (if a then Returns.following ⟨x.lot.event.year+1,2,15⟩ x.lot.closed else none) (reportedHome x)

def coveredTransferValue (x : BrokerBasis) : SaleReporting :=
  .transfer (if transferredAsset x then Returns.following (California.Statute.plusDays 15 x.event) x.closed else none)
    (externalTransfer x)

def organizationBasisValue (x : BrokerBasis) : SaleReporting :=
  let p := ReturnsData.issuerDue x.event
  if issuerRequired x then .issuer x.change (Returns.following p.1 x.closed) (Returns.following p.2 x.closed)
  else .issuer x.change none none

def taxableAcquisitionValue (x : CorporateResolution) : SaleReporting :=
  let need := x.gainsRequired && x.required
  .acquire need (need && x.reportShifted) (need && x.nominee) (x.cash+x.noncash)
    (if need then annualStatements x.event.year x.closed else none)

theorem real_closer_precedence :
    reportingCloser propertyClosing = some .closer ∧
    !dueBroker propertyClosing ∧ dueBroker {propertyClosing with gross := 250001} := by decide +kernel
theorem december_issuer_cap :
    organizationBasisValue routineBroker = .issuer (-270) (some ⟨2026,1,15⟩) (some ⟨2026,1,15⟩) := by decide +kernel
def estateBasisCopyRows (x : ExecutorBasis) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[val (Succession.mandated x.estate) x.appraised],
   [val x.otherFiler x.appraised],
   [day (starts8971 x)],
   [dateIf (starts8971 x).isSome (Succession.plusDays x.due 30)],
   [day (x.actual.map (fun d => Succession.plusDays d 30))],
   [day (correction8971 x)],
   [ok x.excepted],
   [ok x.excepted],
   [day (beneficiary8971 x)]]

def fiduciaryReferencesRows (x : Fin 9) : TradeRows :=


  [[checkIf (x.val == 0) "6212, 6901(g), and 6903"],
   [checkIf (x.val == 1) "2204"],
   [checkIf (x.val == 2) "905(c) and 2016"],
   [checkIf (x.val == 3) "3402(f)(2), (3), (4), and (5)"],
   [checkIf (x.val == 4) "6051"],
   [checkIf (x.val == 5) "Repealed. Pub. L. 89–44, title III, § 305(b) , June 21, 1965 , 79 Stat. 148 ]"],
   [checkIf (x.val == 6) "6805"],
   [checkIf (x.val == 7) "6164"],
   [checkIf (x.val == 8) "6411"]]

def closingCorporationRows (x : CorporateResolution) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  List.flatten
    [[[day (dissolutionNotice x)],
      [day (dissolutionNotice x)],
      [val x.liquidationsRequested (x.cash+x.noncash)],
      [ok (exemptOrgClosing x)],
      [ok x.church],
      [ok x.released],
      [ok (x.required && (x.authorityChange || x.substantial))],
      [ok x.authorityChange],
      [ok x.substantial],
      [ok (x.required && (x.authorityChange || x.substantial))]],
     List.replicate 3 [traceIf true "§6652"]]

def brokerAmountsRows (x : TransactionNotice) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let p := x.lot
  let needs := dueBroker x
  let copy := if needs then Returns.following ⟨p.event.year+1,2,15⟩ p.closed else none
  let r := realFlow x && (reportingCloser x).isSome
  let agent (c : ClosingActor) := ok (r && reportingCloser x == some c)
  let substitute := [BrokerFlow.substituteDividend,.substituteInterest,.otherSubstitute].contains x.flow
  let includeBasis := (reportedBasis x).isSome

  List.flatten
    [List.replicate 4 [valueIf needs (adjustedGrossBroker x)],
     [[day copy],
      [ok (brokerage x)],
      [ok (brokerage x)],
      [ok (x.broker == .dealer)],
      [ok (x.broker == .barter)],
      [ok (x.broker == .paidAgent)],
      [ok (x.broker == .custodian)],
      [ok (x.broker == .managesFarm)],
      [ok (brokerage x)],
      [ok (x.broker == .barter)],
      [ok (brokerage x)]],
     List.replicate 3 [ok substitute],
     [[ok (x.flow == .substituteDividend)],
      [ok (x.flow == .substituteInterest)],
      [ok (x.flow == .otherSubstitute)],
      [day (if substitute then copy else none)],
      [ok r],
      [ok r],
      [agent .closer],
      [agent .lender],
      [agent .sellerBroker],
      [agent .buyerBroker],
      [agent .other],
      [ok r],
      [traceIf r "No separate reporting fee"],
      [val (r && needs) x.gross],
      [val r x.purchaserTax],
      [ok (r && x.subsidized)],
      [ok (exemptHomeSale x)],
      [ok (exemptHomeSale x)],
      [ok (r && !x.subsidized)],
      [ok (exemptHomeSale x)],
      [ok (exemptHomeSale x && x.marriageAssured)],
      [ok (exemptHomeSale x)],
      [valueIf (x.flow == .attorney && needs) (adjustedGrossBroker x)],
      [valueIf (x.flow == .attorney && needs) (adjustedGrossBroker x)],
      [val (x.flow == .attorney) x.overlapFees]],
     List.replicate 4 [valueIf includeBasis (brokerAssetBasis p), ok (includeBasis && p.longTerm)],
     [[ok (includeBasis && p.identified)],
      [ok (includeBasis && p.paper == .average)],
      [val (includeBasis && p.identicalHere) p.washAdded],
      [ok p.qualifyingAccuracyException],
      [ok (coveredAsset p)],
      [ok (coveredAsset p)],
      [ok p.acquiredHere],
      [ok p.priorCoveredStatement],
      [ok (p.paper != .other)],
      [ok ([BasisPaper.stock,.average,.reinvest].contains p.paper)],
      [ok (p.paper == .simpleDebt || p.paper == .complexDebt)],
      [ok (p.paper == .commodity)],
      [ok (p.paper == .digital)],
      [ok (p.paper == .added)],
      [countIf true (basisBegins p)],
      [countIf (p.paper == .stock) (basisBegins p)],
      [countIf (p.paper == .average) (basisBegins p)],
      [countIf (p.paper == .digital) (basisBegins p)],
      [day p.laterRegulatoryDate],
      [ok (p.paper == .digital)],
      [ok (p.sCorporation && includeBasis)],
      [dateIf (x.flow == .shortClosed) p.event],
      [countIf (p.paper == .reinvest) (basisBegins p)],
      [valueIf (optionAdjustment p) p.optionBasis, valueIf (optionAdjustment p) p.optionProceeds],
      [dateIf (x.flow == .optionEnds) p.event],
      [day p.optionAcquiredHere],
      [ok (coveredAsset p)]]]

def coveredTransferRows (x : BrokerBasis) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[valueIf (transferredAsset x) (brokerAssetBasis x)],
   [ok (x.senderBroker || x.otherSender)],
   [ok x.senderBroker],
   [ok x.otherSender],
   [dateIf (transferredAsset x) (California.Statute.plusDays 15 x.event)],
   [ok (externalTransfer x)]]

def organizationBasisRows (x : BrokerBasis) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := issuerRequired x
  let d := ReturnsData.issuerDue x.event

  List.flatten
    [List.replicate 4 [valueIf a x.change],
     [[dateIf a d.1],
      [dateIf a (California.Statute.plusDays 45 x.event)],
      [dateIf a d.2]],
     List.replicate 4 [valueIf a x.change],
     [[dateIf a d.2],
      [ok (x.paper != .other)]],
     List.replicate 3 [ok x.issuerWaivedWithPublicPosting]]

def taxableAcquisitionRows (x : CorporateResolution) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := x.gainsRequired && x.required

  List.flatten
    [List.replicate 5 [val a (x.cash+x.noncash)],
     [[ok (a && x.reportShifted)]],
     List.replicate 3 [ok (a && x.nominee)],
     [[ok x.gainsRequired]],
     List.replicate 4 [val a (x.cash+x.noncash)],
     [[day (if a then annualStatements x.event.year x.closed else none)]]]

inductive BasisAndClosingQuestion where
  | estateBasisCopy (facts : ExecutorBasis)
  | fiduciaryReferences (facts : Fin 9)
  | closingCorporation (facts : CorporateResolution)
  | brokerAmounts (facts : TransactionNotice)
  | coveredTransfer (facts : BrokerBasis)
  | organizationBasis (facts : BrokerBasis)
  | taxableAcquisition (facts : CorporateResolution)
  deriving Repr, ToJson, FromJson

def basisAndClosingPlan : BasisAndClosingQuestion → Plan TradeEffect
  | .estateBasisCopy x => ⟨"US:6035",estateBasisCopyRows x⟩
  | .fiduciaryReferences x => ⟨"US:6040",fiduciaryReferencesRows x⟩
  | .closingCorporation x => ⟨"US:6043",closingCorporationRows x⟩
  | .brokerAmounts x => ⟨"US:6045",brokerAmountsRows x⟩
  | .coveredTransfer x => ⟨"US:6045A",coveredTransferRows x⟩
  | .organizationBasis x => ⟨"US:6045B",organizationBasisRows x⟩
  | .taxableAcquisition x => ⟨"US:6043A",taxableAcquisitionRows x⟩

abbrev basisAndClosingRule := readPlan basisAndClosingPlan
theorem basisAndClosing_cases (k : String) (x : BasisAndClosingQuestion) (v : Judgments TradeEffect) :
    resolve (basisAndClosingRule k) x = some v ↔ permits (basisAndClosingRule k) x v :=
  prescribed_effect _ _ _

def basisAndClosingAnswer (x : BasisAndClosingQuestion) :=
  some (match x with
    | .estateBasisCopy q => estateBasisCopyValue q
    | .fiduciaryReferences q => fiduciaryReferencesValue q
    | .closingCorporation q => closingCorporationValue q
    | .brokerAmounts q => brokerAmountsValue q
    | .coveredTransfer q => coveredTransferValue q
    | .organizationBasis q => organizationBasisValue q
    | .taxableAcquisition q => taxableAcquisitionValue q)

def basisAndClosingCalcRule (k : String) (x : BasisAndClosingQuestion) : Option (Resolution SaleReporting) := do
  let ok : Bool := match x with
    | .estateBasisCopy _ => k == "US:6035"
    | .fiduciaryReferences _ => k == "US:6040"
    | .closingCorporation _ => k == "US:6043"
    | .brokerAmounts _ => k == "US:6045"
    | .coveredTransfer _ => k == "US:6045A"
    | .organizationBasis _ => k == "US:6045B"
    | .taxableAcquisition _ => k == "US:6043A"
  guard ok
  let r ← basisAndClosingAnswer x
  return .onlyWhen true r r

theorem basisAndClosingCalc_exact (k : String) (x : BasisAndClosingQuestion) (r : SaleReporting) :
    resolve (basisAndClosingCalcRule k) x = some r ↔ permits (basisAndClosingCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
