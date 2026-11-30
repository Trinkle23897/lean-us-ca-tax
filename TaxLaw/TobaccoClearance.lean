import TaxLaw.MarketEntries
import TaxLaw.TobaccoAssessment
import TaxLaw.ExcisePeriods

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TobRoute where
  | regular | employeeOrExperiment | bond | exported | federal | customs | returned804
  deriving Repr, DecidableEq, ToJson, FromJson
structure TobaccoRefund where
  eligibleAndProofAccepted : Bool
  ownWithdrawal : Bool
  nonTheftCasualtyHeld : Bool
  previouslyPaid : Bool
  cents : Nat
  deriving Repr, ToJson, FromJson
structure TobaccoMovement where
  lot : TobaccoLaw.Lot
  eventDay : California.Date
  role : TobaccoLaw.Role := .maker
  personalUseProduction : Bool := false
  customsBondedManufacturing : Bool := false
  commercialMachine : Bool := false
  farmingOrDeliveryOnly : Bool := false
  comparablePriceCents : Option Nat := none
  additionalPreparationCents : Nat := 0
  includedFederalCents : Nat := 0
  statedSalesCents : Nat := 0
  imported : Bool := false
  inLieuDuty : Bool := false
  fromPR : Bool := false
  firstWarehouseExit : Option California.Date := none
  foreignTradeZone : Bool := false
  destinedForExport : Bool := false
  route : TobRoute := .regular
  routeBondsAndRulesMet : Bool := false
  prescribedMarks : Bool := true
  toWarehouse : Bool := false
  toManufacturer : Bool := false
  packaged : Bool := false
  originalOrAuthorizedWarehouse : Bool := false
  received : Bool := false
  released : Bool := false
  priorGrossGroupDollars : Nat := 0
  septemberFirstCents : Nat := 0
  unqualifiedDomesticPremises : Bool := false
  deferred : Bool := true
  closed : List California.Date := []
  unpaidProofWithin6501 : Bool := false
  noticeException : Bool := false
  loss : TobaccoRefund := ⟨false,false,false,false,0⟩
  lossDay : California.Date := ⟨2025,1,1⟩
  filed : California.Date := ⟨2025,1,1⟩
  deriving Repr, ToJson, FromJson
def tobMaker (x : TobaccoMovement) :=
  x.commercialMachine || (x.role == .maker && !x.personalUseProduction && !x.customsBondedManufacturing)
def tobRelease (x : TobaccoMovement) : Bool :=
  let maker := tobMaker x || x.role == .paperTubeMaker
  let exporter := (maker || x.role == .warehouse) && x.prescribedMarks
  let product := match x.lot.item with | .sheets .. => false | _ => true
  x.routeBondsAndRulesMet && match x.route with
  | .regular => false
  | .employeeOrExperiment => product && tobMaker x
  | .bond => exporter && (x.toWarehouse || x.toManufacturer)
  | .exported => exporter
  | .federal => maker && x.prescribedMarks
  | .customs => (x.imported || x.fromPR) && (x.toWarehouse || (x.toManufacturer && !x.packaged))
  | .returned804 => x.originalOrAuthorizedWarehouse
def adjustedCigarPrice (x : TobaccoMovement) :=
  match x.lot.item with
  | .roll r _ => x.comparablePriceCents.getD
      (r.saleOrComparableCentsEach + x.additionalPreparationCents - x.includedFederalCents - x.statedSalesCents)
  | _ => 0
def tobaccoAssessmentLot (x : TobaccoMovement) : TobaccoLaw.Lot :=
  let item : TobaccoLaw.Item := match x.lot.item with
    | .roll r n => .roll {r with saleOrComparableCentsEach := adjustedCigarPrice x} n
    | other => other
  let event := (x.lot.federalTaxableEvent || x.unqualifiedDomesticPremises) &&
    !tobRelease x && !(x.imported && x.inLieuDuty)
  {x.lot with item := item, federalTaxableEvent := event}
structure TobaccoEntryBill where
  paired : Option TobaccoLaw.Charges
  releaseFree : Bool
  shift : Bool
  due : Option California.Date
  eft : Bool
  septSafeCents : Option Nat
  reliefCents : Nat × Nat
  deriving Repr, DecidableEq, ToJson
def tobaccoEvent (x : TobaccoMovement) : TobaccoEntryBill :=
  let lot := tobaccoAssessmentLot x
  let act := if x.imported && !x.destinedForExport then x.firstWarehouseExit.getD x.eventDay else x.eventDay
  -- The semimonthly calendar in §5061 has the same September and EFT rules.
  let p : DrinkTaxes.Period := ⟨50001,50001,0,x.priorGrossGroupDollars,act,x.closed,true⟩
  let instant := x.unqualifiedDomesticPremises || !(x.deferred || x.imported || x.fromPR)
  let due := if !lot.federalTaxableEvent then none else if instant then some act else DrinkTaxes.adjusted p
  let eft := DrinkTaxes.eft p
  let safe := if !instant && due.isSome && DrinkTaxes.sept p then
    some (if eft then (11*x.septemberFirstCents+14)/15 else (2*x.septemberFirstCents+2)/3) else none
  let transfer : TobaccoLaw.Transfer :=
    if x.route == .bond then .betweenBonded else
    if (x.route == .customs || x.route == .returned804) && x.toManufacturer then .releasedToBondedManufacturer else .other
  let shift := TobaccoLaw.shifted ⟨transfer,tobRelease x,x.received,x.released⟩
  let validClaim := x.lossDay.valid && x.filed.valid && x.lossDay.stamp ≤ x.filed.stamp
  let onTime := x.filed.stamp ≤ (Procedure.months x.lossDay 6).stamp
  let relief := if validClaim then TobaccoLaw.paidRelief ⟨x.loss.eligibleAndProofAccepted, x.loss.ownWithdrawal,
    x.loss.nonTheftCasualtyHeld,x.loss.previouslyPaid,onTime,x.loss.cents⟩ else (0,0)
  ⟨(TobaccoLaw.rolls lot).toOption,tobRelease x,shift,due,eft,safe,relief⟩
def priceTobaccoMovement (x : TobaccoMovement) : Option TobaccoEntryBill := do
  let v := tobaccoEvent x
  guard (v.paired.isSome && x.eventDay.valid2025 && x.firstWarehouseExit.all California.Date.valid2025 &&
    x.closed.all California.Date.valid && (!((tobaccoAssessmentLot x).federalTaxableEvent) || v.due.isSome))
  return v
def soldTobacco : TobaccoMovement :=
  {lot := TobaccoLaw.JulyLot 3001 true, eventDay := ⟨2025,9,25⟩, septemberFirstCents := 15001}
def bondedTobacco := { soldTobacco with route := .bond, routeBondsAndRulesMet := true, toWarehouse := true }
def tobaccoClaim := { soldTobacco with loss := ⟨true,true,false,true,4026⟩, filed := ⟨2025,7,1⟩ }
theorem september_cigar_claim :
    (tobaccoEvent soldTobacco).septSafeCents = some 10001 ∧
    (tobaccoEvent soldTobacco).due = some ⟨2025,9,29⟩ ∧
    (tobaccoEvent tobaccoClaim).reliefCents = (4026,0) ∧
    (tobaccoEvent {tobaccoClaim with filed := ⟨2025,7,2⟩}).reliefCents = (0,0) :=
  by decide +kernel
theorem tobacco_bond_shift_at_receipt :
    !(tobaccoEvent bondedTobacco).shift && (tobaccoEvent {bondedTobacco with received := true}).shift :=
  by decide +kernel

def tobaccoRatesRows (x : TobaccoMovement) : TradeRows :=
  let v := tobaccoEvent x
  let a := x.lot.item
  let roll := match a with | .roll r _ => some r | _ => none
  let small := roll.any TobaccoLaw.small
  let cigarette := roll.any TobaccoLaw.usCigarette
  let cigar := roll.isSome && !cigarette
  let paper := match a with | .sheets t .. => !t | _ => false
  let tube := match a with | .sheets t .. => t | _ => false
  let tax (b : Bool) := ratioIf (b && v.paired.isSome) ((v.paired.map (·.federalUnits)).getD 0 : Nat) 10000000

  [[tax cigar],
   [tax (cigar && small)],
   [tax (cigar && !small)],
   [tax (cigar && x.comparablePriceCents.isSome)],
   [tax cigarette],
   [tax (cigarette && small)],
   [tax (cigarette && !small)],
   [tax paper],
   [tax tube],
   [tax (a == .snuff || a == .chew)],
   [tax (a == .snuff)],
   [tax (a == .chew)],
   [tax (a == .pipe)],
   [tax (a == .rollOwn)],
   [traceIf (x.imported && !x.inLieuDuty) "Additional to customs duties"]]

def tobaccoScopeRows (x : TobaccoMovement) : TradeRows :=
  let a := x.lot.item
  let roll := match a with | .roll r _ => some r | _ => none
  let small := roll.any TobaccoLaw.small
  let cigarette := roll.any TobaccoLaw.usCigarette
  let plain := roll.any (fun z => z.wrapper == .noTobacco)
  let cigar := roll.isSome && !cigarette
  let paper := match a with | .sheets t .. => !t | _ => false
  let tube := match a with | .sheets t .. => t | _ => false
  let ok (b : Bool) := traceIf b "Included category"

  [[ok true],
   [ok cigar],
   [ok cigarette],
   [ok (cigarette && plain)],
   [ok (cigarette && !plain)],
   [ok (!(paper || tube))],
   [ok (tobMaker x)],
   [ok x.personalUseProduction],
   [ok x.customsBondedManufacturing],
   [traceIf x.commercialMachine "Provider treated as removing manufacturer"],
   [ok paper],
   [ok tube],
   [ok (x.role == .paperTubeMaker)],
   [ok (x.role == .warehouse)],
   [ok (x.role == .warehouse)],
   [ok x.lot.federalTaxableEvent],
   [ok x.imported],
   [ratioIf (cigar && !small) (adjustedCigarPrice x) 100],
   [ratioIf cigar x.additionalPreparationCents 100],
   [ratioIf (cigar && !small) (adjustedCigarPrice x) 100],
   [ratioIf cigar x.includedFederalCents 100],
   [ratioIf cigar x.statedSalesCents 100],
   [checkIf (cigar && !small) "§4216(b) constructive price"],
   [ok (a == .snuff || a == .chew)],
   [ok (a == .snuff)],
   [ok (a == .chew)],
   [ok (a == .pipe)],
   [ok (a == .rollOwn)],
   [ok (x.role == .processor && !x.farmingOrDeliveryOnly)],
   [ok x.farmingOrDeliveryOnly]]

def tobaccoCollectionRows (x : TobaccoMovement) : TradeRows :=
  let v := tobaccoEvent x
  let tax (b : Bool) := ratioIf (b && v.paired.isSome) ((v.paired.map (·.federalUnits)).getD 0 : Nat) 10000000
  let due (b : Bool) := dateIf (b && v.due.isSome) (v.due.getD x.eventDay)

  [[traceIf (!v.shift) "Manufacturer or importer"],
   [traceIf v.shift "Transferee liable"],
   [tax true, due true],
   [due (!x.imported && !x.fromPR)],
   [due x.imported],
   [due x.imported],
   [due (x.firstWarehouseExit.isSome && !x.destinedForExport)],
   [traceIf x.foreignTradeZone "Treat as single warehouse"],
   [traceIf x.destinedForExport "Warehouse rules inapplicable"],
   [due x.fromPR],
   [due v.septSafeCents.isSome],
   [ratioIf (v.eft && v.septSafeCents.isSome) (v.septSafeCents.getD 0 : Nat) 100],
   [ratioIf (!v.eft && v.septSafeCents.isSome) (v.septSafeCents.getD 0 : Nat) 100],
   [due true],
   [due x.unqualifiedDomesticPremises],
   [traceIf v.eft "Mandatory EFT"],
   [checkIf true "Authorized bank receipt"],
   [traceIf (x.unpaidProofWithin6501 && !x.noticeException) "Written opportunity to show cause before assessment", traceIf (x.unpaidProofWithin6501 && x.noticeException) "Immediate assessment"]]

def tobaccoReleaseRows (x : TobaccoMovement) : TradeRows :=
  let free := tobRelease x
  let ok (b : Bool) := traceIf b "Included category"

  [[ok (free && x.route == .employeeOrExperiment)],
   [ok (free && [TobRoute.bond,.exported,.federal].contains x.route)],
   [ok (free && x.route == .customs)],
   [traceIf (free && x.route == .returned804) "Excise portion exempt at release. Restore bond treatment."]]

def tobaccoLossRows (x : TobaccoMovement) : TradeRows :=
  let v := tobaccoEvent x

  [[ratioIf (v.reliefCents.1 > 0) v.reliefCents.1 100],
   [ratioIf (v.reliefCents.2 > 0) v.reliefCents.2 100],
   [dateIf x.loss.previouslyPaid (Procedure.months x.lossDay 6)]]

def tobaccoArticlesCalcRule (k : String) (x : TobaccoMovement) : Option (Resolution TobaccoEntryBill) := do
  guard (["US:5701","US:5702","US:5703","US:5704","US:5705"].contains k)
  let r ← priceTobaccoMovement x
  return .onlyWhen true r r

theorem tobaccoArticlesCalc_exact (k : String) (x : TobaccoMovement) (r : TobaccoEntryBill) :
    resolve (tobaccoArticlesCalcRule k) x = some r ↔ permits (tobaccoArticlesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TobaccoArticlesQuestion where
  | tobaccoRates (facts : TobaccoMovement)
  | tobaccoScope (facts : TobaccoMovement)
  | tobaccoCollection (facts : TobaccoMovement)
  | tobaccoRelease (facts : TobaccoMovement)
  | tobaccoLoss (facts : TobaccoMovement)
  deriving Repr, ToJson, FromJson

def tobaccoArticlesPlan : TobaccoArticlesQuestion → Plan TradeEffect
  | .tobaccoRates x => ⟨"US:5701",tobaccoRatesRows x⟩
  | .tobaccoScope x => ⟨"US:5702",tobaccoScopeRows x⟩
  | .tobaccoCollection x => ⟨"US:5703",tobaccoCollectionRows x⟩
  | .tobaccoRelease x => ⟨"US:5704",tobaccoReleaseRows x⟩
  | .tobaccoLoss x => ⟨"US:5705",tobaccoLossRows x⟩

abbrev tobaccoArticlesRule := readPlan tobaccoArticlesPlan
theorem tobaccoArticles_cases (k : String) (x : TobaccoArticlesQuestion) (v : Judgments TradeEffect) :
    resolve (tobaccoArticlesRule k) x = some v ↔ permits (tobaccoArticlesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
