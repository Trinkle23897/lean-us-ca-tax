import TaxLaw.MarketEntries
import TaxLaw.PassageTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive PhoneService where
  | localAccess | localFacility | combinedUnstated | ordinaryTimeOnly
  | distanceAndTimeDomesticPayment | unlimitedTollArea | teletype
  | reservedChannel | intercommunication | privateSwitching | privateMileage
  deriving Repr, BEq, ToJson, FromJson

inductive PhoneCustomer where
  | ordinary | billedNews | internationalOrRedCross | certifiedServiceMember | commonCarrier
  | exemptHospital | stateAgency | nonprofitSchool | bloodCollector
  deriving Repr, BEq, ToJson, FromJson

structure PhoneChargeItem where
  chargeCents : Nat
  installation : Nat := 0
  separateSalesTax : Nat := 0
  deriving Repr, ToJson, FromJson

structure PhoneInvoice where
  service : PhoneService
  -- If no grouping, put the bill in one group. Otherwise ungrouped
  -- items each get their own singleton group. Coin calls are separate.
  groups : List (List PhoneChargeItem)
  customer : PhoneCustomer := .ordinary
  separatePrivateCharge : Bool := true
  publicCoins : Bool := false
  guaranteedAndFixedPayments : Option Nat := none
  cardTransferToNoncarrier : Option California.Date := none
  cardFaceCents : Nat := 0
  cardSpecifiesLocal : Bool := false
  regulatoryCardValue : Bool := false
  serviceBeforeNovemberUnbilledYearEnd : Bool := false
  certificate : Bool := false
  actualKnowledgeFalse : Bool := false
  revocationNotice : Bool := false
  informationChanged : Bool := false
  alreadyPaid : Bool := false
  deriving Repr, ToJson, FromJson

def localOnlyPhone (x : PhoneInvoice) :=
  x.service == .localAccess || x.service == .localFacility ||
    (!x.separatePrivateCharge && [PhoneService.reservedChannel,.intercommunication,.privateSwitching,.privateMileage].contains x.service)
def statutoryToll (x : PhoneInvoice) :=
  x.service == .distanceAndTimeDomesticPayment || x.service == .unlimitedTollArea
def effectiveCertificate (x : PhoneInvoice) :=
  x.certificate && !x.actualKnowledgeFalse && !x.revocationNotice
def exemptPhoneCustomer (x : PhoneInvoice) :=
  match x.customer with
  | .ordinary => false
  | .billedNews => !localOnlyPhone x
  | .certifiedServiceMember => statutoryToll x
  | .commonCarrier => x.service == PhoneService.unlimitedTollArea
  | _ => effectiveCertificate x
def itemPhoneCost (q : PhoneChargeItem) := q.chargeCents-q.installation-q.separateSalesTax
def usesCoins (x : PhoneInvoice) := x.publicCoins && x.guaranteedAndFixedPayments.isNone

def phoneBases (x : PhoneInvoice) : List Nat :=
  if x.alreadyPaid || exemptPhoneCustomer x ||
     !(localOnlyPhone x || statutoryToll x || x.service == .teletype) then []
  else if x.cardTransferToNoncarrier.isSome then [x.cardFaceCents]
  else if let some v := x.guaranteedAndFixedPayments then [v]
  else (x.groups.map (fun items => (items.map itemPhoneCost).sum)).filter (fun v =>
    !(usesCoins x && (localOnlyPhone x || (statutoryToll x && v < 25))))
def coinTax (cents : Nat) := 5*((3*cents+250)/500)
def statute4251 (x : PhoneInvoice) :=
  ((phoneBases x).map (fun n => if usesCoins x && statutoryToll x then coinTax n else (3*n+50)/100)).sum

structure TelephoneTax where
  statutoryBaseCents : Nat
  statutoryChargeCents : Nat
  ordinaryCollectionCents : Option Nat
  presumedBillDate : Option California.Date
  deriving Repr, DecidableEq, ToJson

def calculatePhone (x : PhoneInvoice) : TelephoneTax :=
  let base := phoneBases x
  let card := x.cardTransferToNoncarrier.isSome
  let localUse : SpecialExcise.Communications :=
    ⟨localOnlyPhone x,false,card && !x.cardSpecifiesLocal,exemptPhoneCustomer x,base⟩
  let due := statute4251 x
  let collect := if card && !x.cardSpecifiesLocal then some 0
    else if SpecialExcise.taxablePhone localUse then some due
    else if due == 0 then some 0 else none
  let stamp := if card then x.cardTransferToNoncarrier
    else if x.serviceBeforeNovemberUnbilledYearEnd then some ⟨2025,12,31⟩ else none
  ⟨base.sum,due,collect,stamp⟩

def phoneChargeRows (x : PhoneInvoice) : TradeRows :=
  let a := calculatePhone x
  let tax (b : Bool) := ratioIf b a.statutoryChargeCents 100
  let card := x.cardTransferToNoncarrier.isSome

  [[tax true],
   [tax true],
   [ratioIf true a.statutoryBaseCents 100],
   [ratioIf true a.statutoryBaseCents 100],
   [tax (localOnlyPhone x)],
   [tax (statutoryToll x)],
   [tax (x.service == .teletype)],
   [ratioIf true 3 100],
   [dateIf x.serviceBeforeNovemberUnbilledYearEnd ⟨2025,12,31⟩],
   [ratioIf card x.cardFaceCents 100],
   [ratioIf card x.cardFaceCents 100],
   [dateIf card (x.cardTransferToNoncarrier.getD ⟨2025,1,1⟩)],
   [ratioIf (card && x.regulatoryCardValue) x.cardFaceCents 100],
   [traceIf (card && !x.cardSpecifiesLocal) "Treat as bundled for collection"]]

def phoneScopeRows (x : PhoneInvoice) : TradeRows :=
  let k := x.service
  let tax (s : PhoneService) := ratioIf (k == s) (statute4251 x) 100
  let priv := [PhoneService.reservedChannel,.intercommunication,.privateSwitching,.privateMileage].contains k

  [[traceIf (localOnlyPhone x) "Local charge"],
   [tax .localAccess],
   [tax .localFacility],
   [traceIf (!localOnlyPhone x) "Outside local service"],
   [traceIf (statutoryToll x) "Statutory toll"],
   [tax .distanceAndTimeDomesticPayment],
   [tax .unlimitedTollArea],
   [tax .teletype],
   [valueIf (priv && x.separatePrivateCharge) 0],
   [traceIf (x.separatePrivateCharge && (k == .reservedChannel || k == .intercommunication)) "Private channel or intercommunication"],
   [tax .reservedChannel],
   [tax .intercommunication],
   [traceIf (x.separatePrivateCharge && (k == .reservedChannel || k == .intercommunication)) "Private channel or intercommunication"],
   [tax .privateSwitching],
   [tax .privateMileage],
   [traceIf (priv && !x.separatePrivateCharge) "Separate charge required for private classification"]]

def phoneReliefRows (x : PhoneInvoice) : TradeRows :=
  let buyer (c : PhoneCustomer) := valueIf (x.customer == c && exemptPhoneCustomer x) 0

  [[ratioIf x.publicCoins (statute4251 x) 100],
   [buyer .billedNews],
   [buyer .internationalOrRedCross],
   [buyer .certifiedServiceMember],
   [valueIf x.alreadyPaid 0],
   [buyer .commonCarrier],
   [ratioIf true ((x.groups.flatten.map PhoneChargeItem.installation).sum) 100],
   [buyer .exemptHospital],
   [buyer .stateAgency],
   [buyer .nonprofitSchool],
   [buyer .bloodCollector],
   [traceIf (effectiveCertificate x) "Statement active"],
   [traceIf (effectiveCertificate x) "Statement active"],
   [traceIf x.actualKnowledgeFalse "Statement terminated"],
   [traceIf x.revocationNotice "Statement terminated"],
   [countIf x.informationChanged 30]]

def phoneSubtotalRows (x : PhoneInvoice) : TradeRows :=
  let p := phoneBases x

  [[ratioIf true p.sum 100],
   [ratioIf true p.sum 100],
   [countIf true p.length],
   [ratioIf (usesCoins x && statutoryToll x) (statute4251 x) 100],
   [ratioIf true ((x.groups.flatten.map PhoneChargeItem.separateSalesTax).sum) 100]]

def phoneAmounts (x : PhoneInvoice) : Option TelephoneTax := do
  guard (x.cardTransferToNoncarrier.all California.Date.valid2025 &&
    x.groups.flatten.all (fun a => a.installation+a.separateSalesTax ≤ a.chargeCents))
  return calculatePhone x
def localPhoneExample : PhoneInvoice :=
  {service := .localAccess, groups := [[⟨2300,200,100⟩]]}
def expiredPhoneCertificate : PhoneInvoice :=
  {localPhoneExample with customer := .nonprofitSchool, certificate := true, revocationNotice := true}
theorem certificate_stops_on_notification :
    statute4251 expiredPhoneCertificate = 60 ∧
    statute4251 {expiredPhoneCertificate with revocationNotice := false} = 0 := by decide +kernel
theorem midpoint_coin_rounds_up : coinTax 250 = 10 ∧ coinTax 249 = 5 := by decide +kernel

def communicationsTaxCalcRule (k : String) (x : PhoneInvoice) : Option (Resolution TelephoneTax) := do
  guard (["US:4251","US:4252","US:4253","US:4254"].contains k)
  let r ← phoneAmounts x
  return .onlyWhen true r r

theorem communicationsTaxCalc_exact (k : String) (x : PhoneInvoice) (r : TelephoneTax) :
    resolve (communicationsTaxCalcRule k) x = some r ↔ permits (communicationsTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive CommunicationsBillIssue where
  | phoneCharge (facts : PhoneInvoice)
  | phoneScope (facts : PhoneInvoice)
  | phoneRelief (facts : PhoneInvoice)
  | phoneSubtotal (facts : PhoneInvoice)
  deriving Repr, ToJson, FromJson

def communicationsTaxPlan : CommunicationsBillIssue → Plan TradeEffect
  | .phoneCharge x => ⟨"US:4251",phoneChargeRows x⟩
  | .phoneScope x => ⟨"US:4252",phoneScopeRows x⟩
  | .phoneRelief x => ⟨"US:4253",phoneReliefRows x⟩
  | .phoneSubtotal x => ⟨"US:4254",phoneSubtotalRows x⟩

abbrev communicationsTaxRule := readPlan communicationsTaxPlan
theorem communicationsTax_cases (k : String) (x : CommunicationsBillIssue) (v : Judgments TradeEffect) :
    resolve (communicationsTaxRule k) x = some v ↔ permits (communicationsTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
