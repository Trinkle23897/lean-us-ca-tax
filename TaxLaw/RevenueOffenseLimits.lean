import TaxLaw.MarketEntries
import TaxLaw.RevenueOffenses

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive RevenueViolation where
  | wagesFalse | wagesOmittedIncrease | backupFalse | perjury | materialAssistance | documentFraud | concealTax | compromiseProperty | compromiseRecord | stampForgery | removed | stampsReused | insufficient | forgedImpression | prepareUsed | tradeUsed | possessionNoExcuse | fraudPackage | suggestedTax | assignedTax | obstruction | threatOnly | rescue | federalDisclosure | otherDisclosure | publication | exchangeInform | shareholder | businessSecret | software7612 | extortion | excessDemand | intentionalDereliction | conspiracy | opportunity | intentionalFacilitation | fraudulentRecord | noReport | undueBenefit | manufactureInterest | fermentedInterest | trustCollection | disclosure7216 | otherUse7216 | auditRequest | failedReport | stampHandling | unpaidInstrument | containerTransfer | markedContainer | registerOrdinary | fuelRegister | airTicket | airAdvertisement | taxPart | inspectFederal | inspectContractor | inspectState
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExecutiveRole where
  | none | executiveOffice | position5312
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OfficialLetter where
  | none | forwardedTaxpayer | allowed6103 | policyChange
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Classification of an established violation under the cited Title 26 provision.
    All specified agency, jurisdictional, conduct and mental-state elements
    are facts of the finding. Amounts below are Title 26 limits per finding. -/
def offenseNumber : RevenueViolation → Nat
  | .wagesFalse | .wagesOmittedIncrease | .backupFalse => 7205
  | .perjury | .materialAssistance | .documentFraud | .concealTax | .compromiseProperty | .compromiseRecord => 7206
  | .stampForgery | .removed | .stampsReused | .insufficient | .forgedImpression | .prepareUsed | .tradeUsed | .possessionNoExcuse | .fraudPackage => 7208
  | .suggestedTax | .assignedTax => 7211
  | .obstruction | .threatOnly | .rescue => 7212
  | .federalDisclosure | .otherDisclosure | .publication | .exchangeInform | .shareholder | .businessSecret | .software7612 => 7213
  | .extortion | .excessDemand | .intentionalDereliction | .conspiracy | .opportunity | .intentionalFacilitation | .fraudulentRecord | .noReport | .undueBenefit | .manufactureInterest | .fermentedInterest => 7214
  | .trustCollection => 7215
  | .disclosure7216 | .otherUse7216 => 7216
  | .auditRequest | .failedReport => 7217
  | .stampHandling | .unpaidInstrument | .containerTransfer | .markedContainer => 7271
  | .registerOrdinary | .fuelRegister => 7272
  | .airTicket | .airAdvertisement | .taxPart => 7275
  | .inspectFederal | .inspectContractor | .inspectState => 72131
structure TaxOffense where
  kind : RevenueViolation
  finding : Bool
  convicted : Bool
  corporation : Bool := false
  federalEmployee : Bool := false
  delegate : Bool := false
  finesImposed : Nat := 0
  informant : Bool := false
  damages : Nat := 0
  propertyValue : Nat := 0
  reasonableDoubt7512 : Bool := false
  outsideControl : Bool := false
  soleGroundPayrollFunds : Bool := false
  permittedByCode : Bool := false
  permittedByCourt : Bool := false
  regulationAllows : Bool := false
  samePersonStateReturn : Bool := false
  aggravated6713 : Bool := false
  official : ExecutiveRole := .none
  letter : OfficialLetter := .none
  receiptByIRS : Bool := false
  subtitleE : Bool := false
  allTaxableFlight : Bool := false
  taxableExcept4262b : Bool := false
  pricedAdvertisement : Bool := false
  fareCents : Nat := 0
  passengerTaxesCents : Nat := 0
  displayedTotal : Option Nat := none
  componentDisclosed : Bool := false
  prominentTotalAndUserTaxDescription : Bool := false
  nonTaxAmountsInTax : Bool := false
  deriving Repr, ToJson, FromJson
def flightTotal (x : TaxOffense) := x.fareCents+x.passengerTaxesCents
def adAffected (x : TaxOffense) :=
  x.pricedAdvertisement && (x.allTaxableFlight || x.taxableExcept4262b)
def forbiddenRequest (x : TaxOffense) :=
  Proceedings.impermissible ⟨x.official != .none,x.letter == .forwardedTaxpayer,
    x.letter == .allowed6103,x.letter == .policyChange,x.finding,x.receiptByIRS,x.kind == .failedReport⟩
def findingOperative (x : TaxOffense) : Bool :=
  if !x.finding then false else
  match x.kind with
  | .trustCollection => !x.reasonableDoubt7512 && !(x.outsideControl && !x.soleGroundPayrollFunds)
  | .disclosure7216 => !(x.permittedByCode || x.permittedByCourt || x.regulationAllows)
  | .otherUse7216 => !(x.samePersonStateReturn || x.regulationAllows)
  | .auditRequest => forbiddenRequest x
  | .failedReport => forbiddenRequest x && x.receiptByIRS
  | .registerOrdinary | .fuelRegister => !x.subtitleE
  | .airTicket => x.allTaxableFlight && x.displayedTotal != some (flightTotal x)
  | .airAdvertisement => adAffected x && (x.displayedTotal != some (flightTotal x) ||
    (x.componentDisclosed && !x.prominentTotalAndUserTaxDescription))
  | .taxPart => (x.allTaxableFlight || adAffected x) && x.componentDisclosed && x.nonTaxAmountsInTax
  | _ => true
def statutoryFineMonths (x : TaxOffense) : Nat × Nat :=
  let k := x.kind
  match offenseNumber k with
  | 7206 => (if x.corporation then 500000 else 100000,36)
  | 7208 => (10000,60)
  | 7212 => if k == .threatOnly then (3000,12) else
      if k == .rescue then (max 500 (2*x.propertyValue),24) else (5000,36)
  | 7213 => if k == .businessSecret then (1000,12) else (5000,60)
  | 7214 => if k == .manufactureInterest || k == .fermentedInterest then (5000,0) else (10000,60)
  | 7215 => (5000,12)
  | 7216 => (if x.aggravated6713 then 100000 else 1000,12)
  | 7217 => (5000,60)
  | 7271 => (50,0)
  | 7272 => (if k == .fuelRegister then 10000 else 50,0)
  | 7275 => (100,0)
  | _ => (1000,12)
structure Title26Sanction where
  operative : Bool
  civil : Bool
  dollars : Nat
  prisonMonths : Nat
  cumulativeAllowed : Bool
  costs : Bool
  discharged : Bool
  awardLimitCents : Nat
  damages : Nat
  reportToTIGTA : Bool
  deriving Repr, DecidableEq, ToJson
def title26Sanction (x : TaxOffense) : Title26Sanction :=
  let k := x.kind
  let n := offenseNumber k
  let active := findingOperative x
  let civil := n == 7271 || n == 7272
  let imposed := active && (civil || x.convicted)
  let z := if imposed then statutoryFineMonths x else (0,0)
  let costs := imposed && [7206,7213,72131,7215,7216,7217].contains n
  let dismissal := (n == 7214 && active && k != .fermentedInterest) ||
    (imposed && (k == .businessSecret || ((k == .federalDisclosure || n == 72131) && x.federalEmployee)))
  let liability := imposed && n == 7214 && k != .manufactureInterest && k != .fermentedInterest
  ⟨active,civil,z.1,z.2,z.2>0 && k != .rescue,costs,dismissal,
   if liability && x.informant then 50 * min z.1 x.finesImposed else 0,
   if liability then x.damages else 0,n == 7217 && forbiddenRequest x && x.receiptByIRS⟩
def quantifyOffense (x : TaxOffense) : Option Title26Sanction := some (title26Sanction x)
def foundOffense (kind : RevenueViolation) : TaxOffense :=
  {kind, finding := true, convicted := true, official := .executiveOffice,
    allTaxableFlight := true, fareCents := 20000, passengerTaxesCents := 1500}
theorem preparation_use_and_disclosure_distinct :
    (title26Sanction {foundOffense .otherUse7216 with samePersonStateReturn := true}).dollars = 0 ∧
    (title26Sanction {foundOffense .disclosure7216 with
      samePersonStateReturn := true, aggravated6713 := true}).dollars = 100000 :=
  by decide +kernel
theorem payroll_funds_do_not_excuse :
    (title26Sanction {foundOffense .trustCollection with
      outsideControl := true, soleGroundPayrollFunds := true}).dollars = 5000 :=
  by decide +kernel

def revenueOffense7205Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars

  [[cap (kind .wagesFalse || kind .wagesOmittedIncrease)],
   [cap (kind .backupFalse)]]

def revenueOffense7206Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7206

  [[ok applicable],
   [cap (kind .perjury)],
   [cap (kind .materialAssistance)],
   [cap (kind .documentFraud)],
   [cap (kind .concealTax)],
   [cap (kind .compromiseProperty || kind .compromiseRecord)],
   [cap (kind .compromiseProperty)],
   [cap (kind .compromiseRecord)],
   [cap applicable, term applicable, ok (applicable && z.costs)]]

def revenueOffense7208Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7208

  [[ok applicable],
   [cap (kind .stampForgery)],
   [cap (kind .removed)],
   [cap (kind .stampsReused || kind .insufficient || kind .forgedImpression)],
   [cap (kind .stampsReused)],
   [cap (kind .insufficient)],
   [cap (kind .forgedImpression)],
   [cap (kind .prepareUsed)],
   [cap (kind .tradeUsed)],
   [cap (kind .possessionNoExcuse)],
   [cap (kind .fraudPackage)],
   [cap applicable, term applicable]]

def revenueOffense7211Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7211

  [[ok applicable],
   [cap (kind .suggestedTax)],
   [cap (kind .assignedTax)],
   [cap applicable, term applicable]]

def revenueOffense7212Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths

  [[cap (kind .threatOnly || kind .obstruction), term (kind .threatOnly || kind .obstruction)],
   [cap (kind .rescue), term (kind .rescue)]]

def revenueOffense7213Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let ok (b : Bool) := traceIf b "Condition applies"

  [[cap (kind .federalDisclosure)],
   [cap (kind .otherDisclosure)],
   [cap (kind .publication)],
   [cap (kind .exchangeInform)],
   [cap (kind .shareholder)],
   [cap (kind .businessSecret)],
   [ok x.delegate],
   [cap (kind .software7612)],
   [checkIf true "§7216"],
   [checkIf true "18 USC §1905"]]

def revenueOffense7214Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7214
  let misconduct := applicable && !(kind .manufactureInterest || kind .fermentedInterest)

  [[ok applicable],
   [cap (kind .extortion)],
   [cap (kind .excessDemand)],
   [cap (kind .intentionalDereliction)],
   [cap (kind .conspiracy)],
   [cap (kind .opportunity)],
   [cap (kind .intentionalFacilitation)],
   [cap (kind .fraudulentRecord)],
   [cap (kind .noReport)],
   [cap (kind .undueBenefit)],
   [cap misconduct, term misconduct, ratioIf misconduct z.awardLimitCents 100, valueIf misconduct z.damages],
   [cap (kind .manufactureInterest || kind .fermentedInterest), ok (kind .manufactureInterest && z.discharged)],
   [checkIf true "18 USC §1901"]]

def revenueOffense7215Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7215

  [[cap applicable, term applicable],
   [ok (!z.operative)],
   [ok x.reasonableDoubt7512],
   [ok (x.outsideControl && !x.soleGroundPayrollFunds)],
   [ok x.soleGroundPayrollFunds]]

def revenueOffense7216Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7216

  [[ok applicable],
   [ok (kind .disclosure7216)],
   [ok (kind .otherUse7216)],
   [cap applicable, term applicable],
   [ok (kind .disclosure7216 && !z.operative)],
   [ok (kind .disclosure7216 && x.permittedByCode)],
   [ok (kind .disclosure7216 && x.permittedByCourt)],
   [ok (kind .otherUse7216 && x.samePersonStateReturn)],
   [ok x.regulationAllows]]

def revenueOffense7217Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7217

  [[ok (forbiddenRequest x)],
   [traceIf z.reportToTIGTA "Report to Treasury Inspector General for Tax Administration"],
   [ok (x.letter != .none)],
   [ok (x.letter == .forwardedTaxpayer)],
   [ok (x.letter == .allowed6103)],
   [ok (x.letter == .policyChange)],
   [cap applicable, term applicable],
   [ok (x.official != .none)],
   [ok (x.official == .executiveOffice)],
   [ok (x.official == .position5312)]]

def revenueOffense7271Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7271

  [[ok applicable],
   [cap (kind .stampHandling)],
   [cap (kind .unpaidInstrument)],
   [cap (kind .containerTransfer || kind .markedContainer)],
   [cap (kind .containerTransfer)],
   [cap (kind .markedContainer)],
   [cap applicable]]

def revenueOffense7272Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let applicable := offenseNumber x.kind == 7272

  [[cap applicable],
   [checkIf applicable "§§4101, 4412, 7011"]]

def revenueOffense7275Rows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 7275

  [[ratioIf x.allTaxableFlight (flightTotal x) 100],
   [ratioIf x.allTaxableFlight x.fareCents 100],
   [ratioIf x.allTaxableFlight x.passengerTaxesCents 100],
   [ok (adAffected x)],
   [ratioIf (adAffected x) (flightTotal x) 100],
   [ok (adAffected x && x.componentDisclosed && !x.prominentTotalAndUserTaxDescription)],
   [ok (kind .taxPart && x.nonTaxAmountsInTax)],
   [traceIf (!x.nonTaxAmountsInTax) "Other amounts may appear in fare or separately"],
   [cap applicable]]

def revenueOffense7213ARows (x : TaxOffense) : TradeRows :=
  let z := title26Sanction x
  let kind (a : RevenueViolation) := x.kind == a
  let cap (b : Bool) := valueIf (b && z.operative) z.dollars
  let term (b : Bool) := countIf (b && z.operative) z.prisonMonths
  let ok (b : Bool) := traceIf b "Condition applies"
  let applicable := offenseNumber x.kind == 72131

  [[ok applicable],
   [ok (kind .inspectFederal)],
   [ok (kind .inspectContractor)],
   [ok (kind .inspectFederal || kind .inspectContractor)],
   [ok (kind .inspectState)],
   [cap applicable, term applicable],
   [ok (applicable && z.discharged)],
   [checkIf applicable "§6103"]]

def federalOffensesCalcRule (k : String) (x : TaxOffense) : Option (Resolution Title26Sanction) := do
  guard (["US:7205","US:7206","US:7208","US:7211","US:7212","US:7213","US:7214","US:7215","US:7216","US:7217","US:7271","US:7272","US:7275","US:7213A"].contains k)
  let r ← quantifyOffense x
  return .onlyWhen true r r

theorem federalOffensesCalc_exact (k : String) (x : TaxOffense) (r : Title26Sanction) :
    resolve (federalOffensesCalcRule k) x = some r ↔ permits (federalOffensesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FederalOffensesQuestion where
  | revenueOffense7205 (facts : TaxOffense)
  | revenueOffense7206 (facts : TaxOffense)
  | revenueOffense7208 (facts : TaxOffense)
  | revenueOffense7211 (facts : TaxOffense)
  | revenueOffense7212 (facts : TaxOffense)
  | revenueOffense7213 (facts : TaxOffense)
  | revenueOffense7214 (facts : TaxOffense)
  | revenueOffense7215 (facts : TaxOffense)
  | revenueOffense7216 (facts : TaxOffense)
  | revenueOffense7217 (facts : TaxOffense)
  | revenueOffense7271 (facts : TaxOffense)
  | revenueOffense7272 (facts : TaxOffense)
  | revenueOffense7275 (facts : TaxOffense)
  | revenueOffense7213A (facts : TaxOffense)
  deriving Repr, ToJson, FromJson

def federalOffensesPlan : FederalOffensesQuestion → Plan TradeEffect
  | .revenueOffense7205 x => ⟨"US:7205",revenueOffense7205Rows x⟩
  | .revenueOffense7206 x => ⟨"US:7206",revenueOffense7206Rows x⟩
  | .revenueOffense7208 x => ⟨"US:7208",revenueOffense7208Rows x⟩
  | .revenueOffense7211 x => ⟨"US:7211",revenueOffense7211Rows x⟩
  | .revenueOffense7212 x => ⟨"US:7212",revenueOffense7212Rows x⟩
  | .revenueOffense7213 x => ⟨"US:7213",revenueOffense7213Rows x⟩
  | .revenueOffense7214 x => ⟨"US:7214",revenueOffense7214Rows x⟩
  | .revenueOffense7215 x => ⟨"US:7215",revenueOffense7215Rows x⟩
  | .revenueOffense7216 x => ⟨"US:7216",revenueOffense7216Rows x⟩
  | .revenueOffense7217 x => ⟨"US:7217",revenueOffense7217Rows x⟩
  | .revenueOffense7271 x => ⟨"US:7271",revenueOffense7271Rows x⟩
  | .revenueOffense7272 x => ⟨"US:7272",revenueOffense7272Rows x⟩
  | .revenueOffense7275 x => ⟨"US:7275",revenueOffense7275Rows x⟩
  | .revenueOffense7213A x => ⟨"US:7213A",revenueOffense7213ARows x⟩

abbrev federalOffensesRule := readPlan federalOffensesPlan
theorem federalOffenses_cases (k : String) (x : FederalOffensesQuestion) (v : Judgments TradeEffect) :
    resolve (federalOffensesRule k) x = some v ↔ permits (federalOffensesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
