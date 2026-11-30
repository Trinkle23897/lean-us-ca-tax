import TaxLaw.MarketEntries
import TaxLaw.UntaxedTransfers
import TaxLaw.RecoveredDistribution
import TaxLaw.NicotineSale
import TaxLaw.HealthFundShares
import TaxLaw.ElectionContinuityForS
import TaxLaw.TobaccoAssessment

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- State classification can include products outside federal chapter 52. -/
structure StateNicotineOrder where
  day : California.Date
  electronic : Option TobaccoLaw.Electronic := none
  humanNicotineOrOtherCertified : Bool := false
  wholesaleCents : Nat := 0
  earlierLiability : Bool := false
  paidReturnClaim : Bool := false
  distributionHere : Bool := false
  event : Stamped.Event := .other
  relief : Stamped.Relief := .none
  homogeneousVerified : Bool := false
  deriving Repr, FromJson, ToJson

structure DistributorStatement where
  customerPaid : Nat := 0
  approvedRestock : Nat := 0
  priceReturned : Nat := 0
  costReturned : Nat := 0
  assessedTaxCents : Nat := 0
  floorSticks : Nat := 0
  stamp25 : Nat := 0
  stamp20 : Nat := 0
  stamp10 : Nat := 0
  recipientTaxCents : Nat := 0
  littleCigarConfirmed : Bool := false
  food : Bool := false
  therapeutic : Bool := false
  samePeriod : Bool := false
  distributorLicense : Bool := false
  interstateOrder : Bool := false
  transportHere : Bool := false
  validStamp : Bool := false
  acceptedApplication : Bool := false
  surtaxesPaid : Bool := false
  forResale : Bool := false
  commonCarrier : Bool := false
  federallyControlledUntaxed : Bool := false
  facilityVA : Bool := false
  caBusinessPlace : Bool := false
  representative : Bool := false
  saleOrOrder : Bool := false
  sampleGift : Bool := false
  saleTaxInapplicable : Bool := false
  recipientLicensed : Bool := false
  recipientObligated : Bool := false
  receiptDelivered : Bool := false
  authenticatedElectronic : Bool := false
  signedReasonStatement : Bool := false
  approvedReasonableWaiver : Bool := false
  knowinglyFalseMaterial : Bool := false
  unlicensedDetermination : Bool := false
  dealerOrWholesalerSnapshot : Bool := false
  licensedIndiciaSnapshot : Bool := false
  floorLate : Bool := false
  obligationBegan : Option California.Date := none
  order : Option Stamped.Transaction := none
  otherOrder : Option StateNicotineOrder := none
  refund : Option Stamped.Claim := none
  deriving Repr, FromJson, ToJson

structure TobaccoTransactionTax where
  sticks : Nat
  taxedSticks : Nat
  other : Bool
  electronic : Bool
  untaxed : Bool
  distribution : Bool
  trigger : Option Stamped.Event
  wasReturned : Bool
  wholesaleCents : Option Nat
  wholesaleBP : Option Nat
  stateUnits : Option Nat
  federalUnits : Option Nat
  exceptionLaw : Option String
  distributor : Bool
  wholesale : Bool
  transporter : Bool
  nexus : Bool
  collectBy : Option California.Date
  recipientDebtCents : Nat
  distributionReport : Option California.Date
  recipientReport : Option California.Date
  unlicensedQuarterCents : Nat
  floorCents : Nat
  stampAdjustmentCents : Nat
  floorDay : California.Date
  floorReturnDay : California.Date
  outboundRelief : Option Stamped.Allowance
  installationSunset : Option California.Date
  deriving Repr, DecidableEq, ToJson

def postDistribution (x : DistributorStatement) : TobaccoTransactionTax :=
  let override := x.littleCigarConfirmed && x.order.any (fun p =>
    match p.item with | .roll r _ => r.wrapper != .noTobacco | _ => false)
  let units := if override then 0 else (x.order.map Stamped.sticks).getD 0
  let electronic := !x.food && !x.therapeutic &&
    (x.otherOrder.bind (·.electronic)).any TobaccoLaw.product
  let ordinary := override || x.order.any (fun p => TobaccoLaw.other p.item) ||
    x.otherOrder.any (fun p => p.humanNicotineOrOtherCertified || electronic)
  let other := ordinary && !x.food && !x.therapeutic
  let sale : Option StateNicotineOrder := x.otherOrder.orElse fun _ => x.order.map fun p =>
    {day := p.day, wholesaleCents := p.beforeDiscountWholesaleCents,
     earlierLiability := p.aroseBefore, paidReturnClaim := p.returnWithClaim, distributionHere := p.here,
     event := p.event, relief := p.route, homogeneousVerified := p.factsAllExemptionsAndTotalLotVerified}
  let allowReturn := x.samePeriod && x.approvedRestock ≤ x.customerPaid &&
    x.customerPaid-x.approvedRestock ≤ x.priceReturned
  let validated := sale.filter (fun p => x.order.isSome != x.otherOrder.isSome &&
    p.homogeneousVerified && p.day.valid2025 && (units > 0 || ordinary || x.otherOrder.isSome) &&
    (!p.paidReturnClaim || (p.earlierLiability && other)) &&
    (!allowReturn || x.costReturned ≤ p.wholesaleCents))
  let untaxed := (units > 0 || other) && validated.any (fun p => Stamped.untaxed (units>0) p.earlierLiability p.paidReturnClaim)
  let event := validated.any (fun p => (units>0 || other) && Stamped.distributes p.distributionHere untaxed p.event)
  let relieved := validated.filter (fun p => event && Stamped.excepted p.day p.event units p.relief)
  let taxable := event && relieved.isNone
  let rate := (validated.filter (fun _ => other && taxable)).map (fun p => TobaccoLaw.caOtherBP p.day)
  let cost := validated.map (fun p => TobaccoLaw.wholesaleBase p.wholesaleCents x.costReturned x.samePeriod (other && allowReturn))
  let taxedSticks := if taxable then units else 0
  let state := cost.map (fun n => TobaccoLaw.caPerStick*taxedSticks + 10*n*rate.getD 0)
  let distributor := event || x.interstateOrder
  let wholesaler := x.forResale && !x.distributorLicense &&
    validated.any (·.distributionHere) && ((units>0 && x.validStamp) || (other && x.surtaxesPaid))
  let mover := Stamped.transporter x.transportHere
    ((units>0 && !x.validStamp) || (other && !x.surtaxesPaid))
    x.distributorLicense x.commonCarrier x.federallyControlledUntaxed
  let nexus := x.caBusinessPlace || x.representative
  let collector := nexus && x.saleTaxInapplicable && !x.recipientLicensed &&
    validated.any (fun p => Stamped.sectionClaimed p.relief != "30105.5") &&
    (((distributor || x.distributorLicense) && x.saleOrOrder) || (x.sampleGift && untaxed))
  let collectOn := if !collector || !x.recipientObligated then none else
    validated.map (fun p => Procedure.later p.day x.obligationBegan)
  let penalty := x.unlicensedDetermination && !x.distributorLicense &&
    !(x.approvedReasonableWaiver && x.signedReasonStatement)
  let stampFloor := if x.licensedIndiciaSnapshot then 250*x.stamp25+200*x.stamp20+100*x.stamp10 else 0
  let floorCost := if x.dealerOrWholesalerSnapshot then 10*x.floorSticks else 0
  { sticks := units
    taxedSticks := taxedSticks
    other := other
    electronic := electronic
    untaxed := untaxed
    distribution := event
    trigger := validated.map (·.event)
    wasReturned := validated.any (·.paidReturnClaim)
    wholesaleCents := cost
    wholesaleBP := rate
    stateUnits := state
    federalUnits := x.order.bind (fun o => ((TobaccoLaw.rolls (Stamped.lot o)).toOption.map (·.federalUnits)))
    exceptionLaw := relieved.map (fun p => Stamped.sectionClaimed p.relief)
    distributor := distributor
    wholesale := wholesaler
    transporter := mover
    nexus := nexus
    collectBy := collectOn
    recipientDebtCents := if collectOn.isSome then x.recipientTaxCents else 0
    distributionReport := (validated.filter (fun _ => distributor || x.distributorLicense)).map (fun p => Procedure.months {p.day with day := 25} 1)
    recipientReport := collectOn.map (fun p => Procedure.months {p with day := 25} 1)
    unlicensedQuarterCents := if penalty then max 200000 x.assessedTaxCents else 0
    floorCents := floorCost
    stampAdjustmentCents := stampFloor
    floorDay := Stamped.openingQuarter ⟨2016,11,9⟩ 90
    floorReturnDay := Stamped.openingQuarter ⟨2016,11,9⟩ 180
    outboundRelief := (x.refund.filter (fun p => Stamped.isExport p.basis)).map Stamped.divided
    installationSunset := validated.bind fun p => match p.relief with
      | .militaryFacilityOrVA d => d.map (fun t => Procedure.months {California.Statute.plusDays 60 t with day := 1} 1)
      | _ => none }

def applyPostDistribution (x : DistributorStatement) := some (postDistribution x)
def rollMarkup (n : Nat) : DistributorStatement :=
  {order := some {Stamped.individual n with event := .sale, route := .none}}

def otherMarkup (month : Nat) : DistributorStatement :=
  {otherOrder := some {day := ⟨2025,month,1⟩, distributionHere := true, wholesaleCents := 10000,
                       humanNicotineOrOtherCertified := true, event := .sale, homogeneousVerified := true}}

theorem state_excise_rates :
    (postDistribution (rollMarkup 20)).stateUnits = some 28700000 ∧
    (postDistribution (otherMarkup 6)).stateUnits = some 529200000 ∧
    (postDistribution (otherMarkup 7)).stateUnits = some 542700000 ∧
    (postDistribution (rollMarkup 20)).floorDay = ⟨2017,4,1⟩ := by decide +kernel

def distributorTax30008Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let mode (e : Stamped.Event) := ok (v.distribution && v.trigger == some e)

  [[ok v.distribution],
   [mode .sale],
   [mode .ownershipUse],
   [mode .retailStockOrMachineForConsumerSale]]

def distributorTax30011Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let cigarette := v.sticks > 0

  [[ok v.distributor],
   [ok (v.distribution && cigarette)],
   [ok (v.distribution && v.other)],
   [ok x.interstateOrder]]

def distributorTax30014Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let cigarette := v.sticks > 0

  [[ok v.transporter],
   [ok (cigarette && !x.validStamp)],
   [ok (v.other && !x.surtaxesPaid)],
   [ok (x.distributorLicense || x.commonCarrier || x.federallyControlledUntaxed)],
   [ok x.distributorLicense],
   [ok x.commonCarrier],
   [ok x.federallyControlledUntaxed]]

def distributorTax30016Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let cigarette := v.sticks > 0

  [[ok v.wholesale],
   [ok (v.wholesale && cigarette)],
   [ok (v.wholesale && v.other)]]

def distributorTax30018Rows (x : DistributorStatement) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.validStamp],
   [ok x.acceptedApplication]]

def distributorTax30102Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let federalLocation := v.exceptionLaw == some "30102"

  [[ok federalLocation],
   [ok (federalLocation && !x.facilityVA)],
   [ok (federalLocation && x.facilityVA)],
   [day v.installationSunset]]

def distributorTax30108Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (v.collectBy.filter fun _ => x.saleOrOrder), ok x.receiptDelivered],
   [day (v.collectBy.filter fun _ => x.sampleGift)],
   [ok v.nexus],
   [ok x.caBusinessPlace],
   [ok x.representative],
   [pay v.collectBy.isSome v.recipientDebtCents]]

def distributorTax30111Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let assessed := v.stateUnits.isSome

  [[traceIf assessed "Exclusive privilege of distribution tax"],
   [traceIf assessed "Sales, use and other listed charges remain applicable"]]

def distributorTax30121Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let cigarette := v.sticks > 0
  let assessed := v.stateUnits.isSome

  [[ok assessed],
   [ok cigarette],
   [ok v.other],
   [ok v.electronic],
   [traceIf assessed "Cigarette and Tobacco Products Surtax Fund"]]

def distributorTax30123Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let cigarette := v.sticks > 0
  let wholesaleRate := fractionProjection v.wholesaleBP (fun n => (n,10000))
  let value := centProjection v.wholesaleCents id

  [[ratioIf cigarette v.taxedSticks 80],
   [wholesaleRate],
   [value]]

def distributorTax30182Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.distributionReport],
   [ok x.authenticatedElectronic]]

def distributorTax30183Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let cigarette := v.sticks > 0
  let value := centProjection v.wholesaleCents id
  let transfer := day v.recipientReport

  [[transfer, countIf cigarette v.sticks],
   [transfer, value]]

def distributorTax30211Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ratioIf x.unlicensedDetermination v.unlicensedQuarterCents 400],
   [val (x.signedReasonStatement && x.knowinglyFalseMaterial) 1000]]

def distributorTax30005_5Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.other && v.untaxed)],
   [ok (v.other && v.untaxed && !v.wasReturned)],
   [ok (v.other && v.wasReturned)]]

def distributorTax30103_5Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let investigator := v.exceptionLaw == some "30103.5"

  [[ok investigator],
   [traceIf investigator "Agency distributor license exempt"],
   [traceIf investigator "Authorized distributions exempt from collection and remittance"]]

def distributorTax30130_50Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let cigarette := v.sticks > 0
  let assessed := v.stateUnits.isSome

  [[ok assessed],
   [traceIf assessed "Health tax definitions"],
   [ok cigarette],
   [ok v.other]]

def distributorTax30130_51Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let cigarette := v.sticks > 0
  let assessed := v.stateUnits.isSome
  let wholesaleRate := fractionProjection v.wholesaleBP (fun n => (n,10000))

  [[dateIf true v.floorDay],
   [pay cigarette (10*v.taxedSticks)],
   [ok v.electronic, wholesaleRate],
   [traceIf assessed "Increment assigned to healthcare, research and prevention fund"]]

def distributorTax30130_52Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[dateIf true v.floorDay],
   [pay x.dealerOrWholesalerSnapshot v.floorCents],
   [dateIf x.dealerOrWholesalerSnapshot v.floorReturnDay],
   [pay x.licensedIndiciaSnapshot v.stampAdjustmentCents],
   [pay x.licensedIndiciaSnapshot (250*x.stamp25)],
   [pay x.licensedIndiciaSnapshot (200*x.stamp20)],
   [pay x.licensedIndiciaSnapshot (100*x.stamp10)],
   [dateIf x.licensedIndiciaSnapshot v.floorReturnDay],
   [pay true (v.floorCents+v.stampAdjustmentCents)],
   [dateIf x.floorLate v.floorReturnDay]]

def distributorTax30131_1Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"
  let cigarette := v.sticks > 0
  let assessed := v.stateUnits.isSome

  [[ok assessed],
   [ok cigarette],
   [ok v.other]]

def distributorTax30131_2Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let cigarette := v.sticks > 0
  let wholesaleRate := fractionProjection v.wholesaleBP (fun n => (n,10000))
  let value := centProjection v.wholesaleCents id

  [[ratioIf cigarette v.taxedSticks 40],
   [wholesaleRate],
   [value]]

def distributorTax30176_1Rows (x : DistributorStatement) : TradeRows :=
  let v := postDistribution x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.outboundRelief (fun z => z.refundCents+z.creditCents)],
   [ok (x.refund.any (fun z => Stamped.isExport z.basis && !Stamped.applies z))]]

def exciseDistributorCalcRule (k : String) (x : DistributorStatement) : Option (Resolution TobaccoTransactionTax) := do
  guard (["CA:30008@RTC30008.19896343","CA:30011@RTC30011.19896345","CA:30014@RTC30014.20165.1","CA:30016@RTC30016.200125118","CA:30018@RTC30018.2002112454","CA:30102@RTC30102.199213366","CA:30108@RTC30108.20165.3","CA:30111@RTC30111.198963417","CA:30121@RTC30121.20163.1","CA:30123@RTC30123.20014262","CA:30182@RTC30182.202143221","CA:30183@RTC30183.202143222","CA:30211@RTC30211.2004829","CA:30005.5@RTC30005.5.20072951","CA:30103.5@RTC30103.5.199994134","CA:30130.50@RTC30130.50.20164.1","CA:30130.51@RTC30130.51.20164.1","CA:30130.52@RTC30130.52.20164.1","CA:30131.1@RTC30131.1.20163.2","CA:30131.2@RTC30131.2.20014263","CA:30176.1@RTC30176.1.200125121"].contains k)
  let r ← applyPostDistribution x
  return .onlyWhen true r r

theorem exciseDistributorCalc_exact (k : String) (x : DistributorStatement) (r : TobaccoTransactionTax) :
    resolve (exciseDistributorCalcRule k) x = some r ↔ permits (exciseDistributorCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ExciseDistributorQuestion where
  | distributorTax30008 (facts : DistributorStatement)
  | distributorTax30011 (facts : DistributorStatement)
  | distributorTax30014 (facts : DistributorStatement)
  | distributorTax30016 (facts : DistributorStatement)
  | distributorTax30018 (facts : DistributorStatement)
  | distributorTax30102 (facts : DistributorStatement)
  | distributorTax30108 (facts : DistributorStatement)
  | distributorTax30111 (facts : DistributorStatement)
  | distributorTax30121 (facts : DistributorStatement)
  | distributorTax30123 (facts : DistributorStatement)
  | distributorTax30182 (facts : DistributorStatement)
  | distributorTax30183 (facts : DistributorStatement)
  | distributorTax30211 (facts : DistributorStatement)
  | distributorTax30005_5 (facts : DistributorStatement)
  | distributorTax30103_5 (facts : DistributorStatement)
  | distributorTax30130_50 (facts : DistributorStatement)
  | distributorTax30130_51 (facts : DistributorStatement)
  | distributorTax30130_52 (facts : DistributorStatement)
  | distributorTax30131_1 (facts : DistributorStatement)
  | distributorTax30131_2 (facts : DistributorStatement)
  | distributorTax30176_1 (facts : DistributorStatement)
  deriving Repr, ToJson, FromJson

def exciseDistributorPlan : ExciseDistributorQuestion → Plan TradeEffect
  | .distributorTax30008 x => ⟨"CA:30008@RTC30008.19896343",distributorTax30008Rows x⟩
  | .distributorTax30011 x => ⟨"CA:30011@RTC30011.19896345",distributorTax30011Rows x⟩
  | .distributorTax30014 x => ⟨"CA:30014@RTC30014.20165.1",distributorTax30014Rows x⟩
  | .distributorTax30016 x => ⟨"CA:30016@RTC30016.200125118",distributorTax30016Rows x⟩
  | .distributorTax30018 x => ⟨"CA:30018@RTC30018.2002112454",distributorTax30018Rows x⟩
  | .distributorTax30102 x => ⟨"CA:30102@RTC30102.199213366",distributorTax30102Rows x⟩
  | .distributorTax30108 x => ⟨"CA:30108@RTC30108.20165.3",distributorTax30108Rows x⟩
  | .distributorTax30111 x => ⟨"CA:30111@RTC30111.198963417",distributorTax30111Rows x⟩
  | .distributorTax30121 x => ⟨"CA:30121@RTC30121.20163.1",distributorTax30121Rows x⟩
  | .distributorTax30123 x => ⟨"CA:30123@RTC30123.20014262",distributorTax30123Rows x⟩
  | .distributorTax30182 x => ⟨"CA:30182@RTC30182.202143221",distributorTax30182Rows x⟩
  | .distributorTax30183 x => ⟨"CA:30183@RTC30183.202143222",distributorTax30183Rows x⟩
  | .distributorTax30211 x => ⟨"CA:30211@RTC30211.2004829",distributorTax30211Rows x⟩
  | .distributorTax30005_5 x => ⟨"CA:30005.5@RTC30005.5.20072951",distributorTax30005_5Rows x⟩
  | .distributorTax30103_5 x => ⟨"CA:30103.5@RTC30103.5.199994134",distributorTax30103_5Rows x⟩
  | .distributorTax30130_50 x => ⟨"CA:30130.50@RTC30130.50.20164.1",distributorTax30130_50Rows x⟩
  | .distributorTax30130_51 x => ⟨"CA:30130.51@RTC30130.51.20164.1",distributorTax30130_51Rows x⟩
  | .distributorTax30130_52 x => ⟨"CA:30130.52@RTC30130.52.20164.1",distributorTax30130_52Rows x⟩
  | .distributorTax30131_1 x => ⟨"CA:30131.1@RTC30131.1.20163.2",distributorTax30131_1Rows x⟩
  | .distributorTax30131_2 x => ⟨"CA:30131.2@RTC30131.2.20014263",distributorTax30131_2Rows x⟩
  | .distributorTax30176_1 x => ⟨"CA:30176.1@RTC30176.1.200125121",distributorTax30176_1Rows x⟩

abbrev exciseDistributorRule := readPlan exciseDistributorPlan
theorem exciseDistributor_cases (k : String) (x : ExciseDistributorQuestion) (v : Judgments TradeEffect) :
    resolve (exciseDistributorRule k) x = some v ↔ permits (exciseDistributorRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
