import TaxLaw.MarketEntries
import TaxLaw.ExciseSanctions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive LiquorCharge where
  | operations | records | marks | denatured | fraudulentClaim | drawbackAid | relanding
  | wine | beerMaking | beerRemoval | missingSign | falseSign | unmarkedSite
  | findingA5685 | findingB5685 | possession | civil
  deriving Repr, DecidableEq, ToJson, FromJson

structure LiquorCase where
  charge : LiquorCharge
  paragraph : Nat := 1
  -- Includes the required mental element and any in-paragraph exception.
  elementsEstablished : Bool := false
  lawfulDomestic : Bool := false
  lawfulImport : Bool := false
  fraud : Bool := false
  intentToAssist : Bool := false
  qualifiedBrewery : Bool := false
  exempt5053 : Bool := false
  lawfulOperator : Bool := false
  worker : Bool := false
  unexplainedPresenceAtTrial : Bool := false
  wrongfulDrawback : Nat := 0
  dueDollars : Nat := 0
  paidTimely : Nat := 0
  paidRemaining : Bool := false
  promptRemoval : Bool := false
  returned5215 : Bool := false
  missingRequiredMark : Bool := false
  missingRequiredClosure : Bool := false
  unregisteredApparatus : Bool := false
  unnotifiedRemoval : Bool := false
  unnotifiedSetup : Bool := false
  distillerGround5615 : Bool := false
  vinegarAlcoholBps : Nat := 0
  removedVinegarProofBps : Nat := 0
  covered5207 : Bool := false
  permittedFraud : Bool := false
  unlawfulUntaxedRemoval : Bool := false
  fictitiousProofUntaxed : Bool := false
  eligibleOffsiteSeizure : Bool := false
  impracticableEquipmentStorage : Bool := false
  untaxedGoodsOutsideTransit : Bool := false
  credibleWitnesses : Nat := 0
  destroyedUnder5609 : Bool := false
  destroyed : California.Date := ⟨2025,1,1⟩
  applied : California.Date := ⟨2025,12,31⟩
  noViolation : Bool := false
  innocentOwner : Bool := false
  interestValue : Nat := 0
  seizedLiquor : Bool := false
  forfeitedLiquor : Bool := false
  otherDisposalLaw : Bool := false
  officialNeed : Bool := false
  medicalCharityNeed : Bool := false
  courtSale : Bool := false
  exception5243 : Bool := false
  goodCauseToHold : Bool := false
  deriving Repr, ToJson, FromJson

def printedLiquorLimit (x : LiquorCase) : Option Proceedings.Printed := do
  guard x.elementsEstablished
  let numbered (highest : Nat) := decide (1 ≤ x.paragraph ∧ x.paragraph ≤ highest)
  let felony := Proceedings.stated 10000 60
  let misdemeanor := Proceedings.stated 1000 12
  match x.charge with
  | .operations =>
    guard (numbered 15 && (x.paragraph != 9 || !(x.lawfulDomestic || x.lawfulImport)) &&
      (x.paragraph != 10 || x.fraud || x.intentToAssist))
    return felony
  | .marks =>
    guard (numbered 7 && (![2,6].contains x.paragraph || x.fraud))
    return felony
  | .denatured => guard (numbered 4); return felony
  | .records => guard (numbered 5); AlcoholLaw.penalty .spiritsDocument x.fraud
  | .wine => AlcoholLaw.penalty .wineRequirement x.fraud
  | .fraudulentClaim => guard x.fraud; return Proceedings.stated 0 60
  | .drawbackAid | .relanding => return Proceedings.stated 5000 36
  | .beerMaking => guard (!(x.qualifiedBrewery || x.exempt5053)); return misdemeanor
  | .falseSign => guard (!x.lawfulOperator); return misdemeanor
  | .beerRemoval | .missingSign | .unmarkedSite => return misdemeanor
  | .findingA5685 => return Proceedings.stated 5000 120
  | .findingB5685 => return Proceedings.stated 0 240
  | .possession => return Proceedings.stated 5000 12
  | .civil => none

def accompanyingAssets (x : LiquorCase) : Option String :=
  match x.charge with
  | .denatured => some "Business personal property and premises"
  | .drawbackAid => some "Shipment vessel irrespective of master's conviction"
  | .relanding => some "Spirits and conveyances"
  | .wine => if x.fraud then some "Products and materials used" else none
  | .unmarkedSite => some "Conveyances used"
  | .findingA5685 | .findingB5685 => some "Statutory property under §5872"
  | _ => none

structure LiquorConsequence where
  printed : Option Proceedings.Printed
  assets : Option String
  drawbackForfeit : Nat
  unrebutted : Bool
  latePenaltyCents : Nat
  taxpaidForfeit : Bool
  packageForfeit : Bool
  propertyClasses : List Nat
  canDestroy : Bool
  reimbursementCeiling : Option Nat
  taxBeforePossession : Nat
  deriving Repr, DecidableEq, ToJson

def liquorSanction (x : LiquorCase) : LiquorConsequence :=
  let p := printedLiquorLimit x
  let operation (i : Nat) := p.isSome && x.charge == .operations && x.paragraph == i
  let grounds := [x.unregisteredApparatus || operation 1, x.unnotifiedRemoval || x.unnotifiedSetup,
    x.distillerGround5615, x.vinegarAlcoholBps > 1500 || x.removedVinegarProofBps > 200,
    x.covered5207 && x.fraud && ((p.isSome && x.charge == .records) || x.permittedFraud),
    x.unlawfulUntaxedRemoval, x.fictitiousProofUntaxed]
  { printed := p
    assets := if p.isSome then accompanyingAssets x else none
    drawbackForfeit := if p.isSome && x.charge == .fraudulentClaim then 3*x.wrongfulDrawback else 0
    unrebutted := x.unexplainedPresenceAtTrial &&
      ((x.charge == .operations && x.paragraph == 4) || (x.charge == .unmarkedSite && x.worker))
    latePenaltyCents := AlcoholLaw.plusFiveCents x.dueDollars x.paidTimely
    taxpaidForfeit := AlcoholLaw.forfeited x.paidRemaining x.promptRemoval x.returned5215
    packageForfeit := x.missingRequiredMark || x.missingRequiredClosure
    propertyClasses := (grounds.zipIdx 1).filterMap (fun (b, i) => if b then some i else none)
    canDestroy := x.eligibleOffsiteSeizure && x.credibleWitnesses ≥ 1 &&
      (x.impracticableEquipmentStorage || x.untaxedGoodsOutsideTransit)
    reimbursementCeiling := if x.destroyedUnder5609 && x.destroyed.valid && x.applied.valid then
      AlcoholLaw.refundSeizure (x.destroyed,x.applied,x.noViolation,x.innocentOwner,x.interestValue) else none
    taxBeforePossession := if x.courtSale && !x.exception5243 then x.dueDollars else 0 }

def reviewLiquorSanction (x : LiquorCase) := some (liquorSanction x)
def alcoholFinding : LiquorCase :=
  { charge := .fraudulentClaim, elementsEstablished := true, fraud := true,
    wrongfulDrawback := 700, dueDollars := 450, paidTimely := 400 }
def seizureFinding : LiquorCase :=
  { charge := .civil, seizedLiquor := true, destroyedUnder5609 := true, innocentOwner := true,
    interestValue := 800, paidRemaining := true, missingRequiredMark := true }

theorem fraudulent_drawback_triples_attempt :
    (liquorSanction alcoholFinding).drawbackForfeit = 2100 ∧
    (liquorSanction alcoholFinding).latePenaltyCents = 250 := by decide +kernel
theorem liquor_presence_is_independent :
    let z := liquorSanction { charge := .operations, paragraph := 4, unexplainedPresenceAtTrial := true }
    z.unrebutted = true ∧ z.printed = none := by decide +kernel
theorem destruction_claim_anniversary :
    (liquorSanction {seizureFinding with applied := ⟨2026,1,1⟩}).reimbursementCeiling = some 800 ∧
    (liquorSanction {seizureFinding with applied := ⟨2026,1,2⟩}).reimbursementCeiling = none :=
  by decide +kernel

def spiritsOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let evidence (b : Bool) := traceIf (b && v.unrebutted) "Trial inference from unexplained presence"
  let flag (b : Bool) := traceIf b "Applicable finding"
  let op9 := x.charge == .operations && x.paragraph == 9
  let op10 := x.charge == .operations && x.paragraph == 10

  [[fine (x.charge == .operations), term (x.charge == .operations)],
   [flag (x.charge == .operations && x.paragraph == 1 && valid)],
   [flag (x.charge == .operations && x.paragraph == 2 && valid)],
   [flag (x.charge == .operations && x.paragraph == 3 && valid)],
   [flag (x.charge == .operations && x.paragraph == 4 && valid)],
   [flag (x.charge == .operations && x.paragraph == 5 && valid)],
   [flag (x.charge == .operations && x.paragraph == 6 && valid)],
   [flag (x.charge == .operations && x.paragraph == 7 && valid)],
   [flag (x.charge == .operations && x.paragraph == 8 && valid)],
   [flag (x.charge == .operations && x.paragraph == 9 && valid)],
   [traceIf (op9 && x.lawfulDomestic) "Domestic exception"],
   [traceIf (op9 && x.lawfulImport) "Import exception"],
   [flag (op10 && valid)],
   [flag (op10 && x.fraud)],
   [flag (op10 && x.intentToAssist)],
   [flag (x.charge == .operations && x.paragraph == 11 && valid)],
   [flag (x.charge == .operations && x.paragraph == 12 && valid)],
   [flag (x.charge == .operations && x.paragraph == 13 && valid)],
   [flag (x.charge == .operations && x.paragraph == 14 && valid)],
   [flag (x.charge == .operations && x.paragraph == 15 && valid)],
   [fine (x.charge == .operations), term (x.charge == .operations)],
   [evidence (x.charge == .operations && x.paragraph == 4)]]

def documentOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let flag (b : Bool) := traceIf b "Applicable finding"
  let doc := x.charge == .records

  [[fine (doc && x.fraud), term (doc && x.fraud)],
   [flag (doc && valid && x.fraud && x.paragraph == 1)],
   [flag (doc && valid && x.fraud && x.paragraph == 2)],
   [flag (doc && valid && x.fraud && x.paragraph == 3)],
   [flag (doc && valid && x.fraud && x.paragraph == 4)],
   [flag (doc && valid && x.fraud && x.paragraph == 5)],
   [fine (doc && x.fraud), term (doc && x.fraud)],
   [fine (doc && !x.fraud), term (doc && !x.fraud)],
   [flag (doc && valid && !x.fraud && x.paragraph == 1)],
   [flag (doc && valid && !x.fraud && x.paragraph == 2)],
   [flag (doc && valid && !x.fraud && x.paragraph == 3)],
   [flag (doc && valid && !x.fraud && x.paragraph == 4)],
   [flag (doc && valid && !x.fraud && x.paragraph == 5)],
   [fine (doc && !x.fraud), term (doc && !x.fraud)]]

def containerOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let flag (b : Bool) := traceIf b "Applicable finding"

  [[fine (x.charge == .marks), term (x.charge == .marks)],
   [flag (x.charge == .marks && x.paragraph == 1 && valid)],
   [flag (x.charge == .marks && x.paragraph == 2 && valid)],
   [flag (x.charge == .marks && x.paragraph == 3 && valid)],
   [flag (x.charge == .marks && x.paragraph == 4 && valid)],
   [flag (x.charge == .marks && x.paragraph == 5 && valid)],
   [flag (x.charge == .marks && x.paragraph == 6 && valid)],
   [flag (x.charge == .marks && x.paragraph == 7 && valid)],
   [fine (x.charge == .marks), term (x.charge == .marks)],
   [checkIf (x.charge == .marks) "Enforcement under §7608"]]

def denaturedOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let flag (b : Bool) := traceIf b "Applicable finding"
  let seized (b : Bool) := traceIf (b && v.assets.isSome) (v.assets.getD "")

  [[flag (x.charge == .denatured && valid)],
   [flag (x.charge == .denatured && x.paragraph == 1 && valid)],
   [flag (x.charge == .denatured && x.paragraph == 2 && valid)],
   [flag (x.charge == .denatured && x.paragraph == 3 && valid)],
   [flag (x.charge == .denatured && x.paragraph == 4 && valid)],
   [fine (x.charge == .denatured), term (x.charge == .denatured), seized (x.charge == .denatured)]]

def drawbackOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let seized (b : Bool) := traceIf (b && v.assets.isSome) (v.assets.getD "")
  let aid := x.charge == .drawbackAid
  let claim := x.charge == .fraudulentClaim
  let back := x.charge == .relanding

  [[fine aid, term (aid || claim), valueIf (claim && valid) v.drawbackForfeit, seized aid],
   [fine back, term back, seized back]]

def seizedGoodsRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let flag (b : Bool) := traceIf b "Applicable finding"

  [[traceIf v.canDestroy "Destruction before credible witness. Officer reports and samples as required."],
   [dateIf x.destroyedUnder5609 (Procedure.months x.destroyed 12)],
   [flag (x.destroyedUnder5609 && x.noViolation)],
   [flag (x.destroyedUnder5609 && x.innocentOwner)],
   [valueIf v.reimbursementCeiling.isSome (v.reimbursementCeiling.getD 0 : Nat)]]

def taxpaidRemainingRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let flag (b : Bool) := traceIf b "Applicable finding"

  [[traceIf v.taxpaidForfeit "Forfeit goods"],
   [traceIf (x.paidRemaining && !v.taxpaidForfeit) "Statutory exception"],
   [flag (x.paidRemaining && x.promptRemoval)],
   [flag (x.paidRemaining && x.returned5215)]]

def improperPackageRows (x : LiquorCase) : TradeRows :=


  [[traceIf x.missingRequiredMark "Forfeit contents"],
   [traceIf x.missingRequiredClosure "Forfeit contents"]]

def propertyForfeitureRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let flag (b : Bool) := traceIf b "Applicable finding"
  let hit (n : Nat) := v.propertyClasses.contains n
  let site := x.charge == .unmarkedSite

  [[flag (!v.propertyClasses.isEmpty)],
   [traceIf (hit 1) "Unregistered apparatus and covered personal property"],
   [flag (hit 2)],
   [flag x.unnotifiedRemoval],
   [flag x.unnotifiedSetup],
   [flag (hit 3)],
   [traceIf (hit 3) "On-site goods and apparatus"],
   [traceIf (hit 3) "Covered materials and personal property"],
   [traceIf (hit 3) "Distiller's right in land"],
   [traceIf (hit 3) "Knowing permitter's interest in land"],
   [traceIf (hit 3) "Covered personal property of permitter"],
   [traceIf (hit 3) "Consented ingress or egress interest"],
   [flag (x.vinegarAlcoholBps > 1500)],
   [flag (x.removedVinegarProofBps > 200)],
   [flag (hit 5)],
   [flag (hit 5 && x.paragraph == 1)],
   [flag (hit 5 && x.paragraph == 2)],
   [flag (hit 5 && x.paragraph == 3)],
   [flag (hit 5 && x.paragraph == 4)],
   [flag (hit 5 && x.paragraph == 5)],
   [flag (hit 5 && x.permittedFraud)],
   [traceIf (hit 5) "Forfeit interests in plant, site and related property"],
   [traceIf (hit 6) "Forfeit removed spirits"],
   [traceIf (hit 7) "Forfeit altered spirits"]]

def wineOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let seized (b : Bool) := traceIf (b && v.assets.isSome) (v.assets.getD "")
  let wine := x.charge == .wine

  [[fine (wine && x.fraud), term (wine && x.fraud), seized wine],
   [fine (wine && !x.fraud), term (wine && !x.fraud)]]

def beerOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)

  [[fine (x.charge == .beerMaking), term (x.charge == .beerMaking), traceIf (x.qualifiedBrewery || x.exempt5053) "Lawful production"],
   [fine (x.charge == .beerRemoval), term (x.charge == .beerRemoval)]]

def signOffensesRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let evidence (b : Bool) := traceIf (b && v.unrebutted) "Trial inference from unexplained presence"
  let seized (b : Bool) := traceIf (b && v.assets.isSome) (v.assets.getD "")
  let site := x.charge == .unmarkedSite

  [[fine (x.charge == .missingSign), term (x.charge == .missingSign)],
   [fine (x.charge == .falseSign), term (x.charge == .falseSign)],
   [fine site, term site, seized site],
   [evidence (site && x.worker)]]

def spiritsArrearsRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x

  [[ratioIf (x.dueDollars > x.paidTimely) v.latePenaltyCents 100],
   [traceIf (v.latePenaltyCents > 0) "Additional amount collected as tax"],
   [checkIf (v.latePenaltyCents > 0) "6601"],
   [checkIf (v.latePenaltyCents > 0) "6651"],
   [checkIf (v.latePenaltyCents > 0) "6653"],
   [checkIf (v.latePenaltyCents > 0) "6656"],
   [checkIf (v.latePenaltyCents > 0) "7201"],
   [checkIf (v.latePenaltyCents > 0) "7203"]]

def liquorAggravationRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)
  let seized (b : Bool) := traceIf (b && v.assets.isSome) (v.assets.getD "")

  [[fine (x.charge == .findingA5685), term (x.charge == .findingA5685)],
   [term (x.charge == .findingB5685)],
   [seized (x.charge == .findingA5685 || x.charge == .findingB5685)],
   [checkIf (x.charge == .findingB5685) "Classification under §5845(b)"]]

def liquorPropertyRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let valid := v.printed.isSome
  let fine (b : Bool) := valueIf (b && valid) ((v.printed.map (·.fineDollarsHere)).getD 0 : Nat)
  let term (b : Bool) := countIf (b && valid) ((v.printed.bind (·.maximumMonthsForNaturalPerson)).getD 0)

  [[fine (x.charge == .possession), term (x.charge == .possession)],
   [checkIf (x.charge == .possession && valid) "§7302"]]

def liquorDisposalRows (x : LiquorCase) : TradeRows :=
  let v := liquorSanction x
  let flag (b : Bool) := traceIf b "Applicable finding"

  [[traceIf x.forfeitedLiquor "Deliver to GSA"],
   [traceIf x.forfeitedLiquor "GSA disposes under its rules"],
   [flag (x.forfeitedLiquor && x.officialNeed)],
   [flag (x.forfeitedLiquor && x.medicalCharityNeed)],
   [traceIf x.forfeitedLiquor "Destruction permitted"],
   [traceIf (x.seizedLiquor && !x.otherDisposalLaw && !x.forfeitedLiquor) "Defer disposal"],
   [traceIf x.forfeitedLiquor "GSA disposes under its rules"],
   [traceIf x.seizedLiquor "Preserve remission and compromise authority"],
   [valueIf (x.courtSale && !x.exception5243) v.taxBeforePossession],
   [traceIf x.goodCauseToHold "Court may deny return on bond"]]

def alcoholSanctionsCalcRule (k : String) (x : LiquorCase) : Option (Resolution LiquorConsequence) := do
  guard (["US:5601","US:5603","US:5604","US:5607","US:5608","US:5609","US:5612","US:5613","US:5615","US:5661","US:5674","US:5681","US:5684","US:5685","US:5686","US:5688"].contains k)
  let r ← reviewLiquorSanction x
  return .onlyWhen true r r

theorem alcoholSanctionsCalc_exact (k : String) (x : LiquorCase) (r : LiquorConsequence) :
    resolve (alcoholSanctionsCalcRule k) x = some r ↔ permits (alcoholSanctionsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AlcoholSanctionsQuestion where
  | spiritsOffenses (facts : LiquorCase)
  | documentOffenses (facts : LiquorCase)
  | containerOffenses (facts : LiquorCase)
  | denaturedOffenses (facts : LiquorCase)
  | drawbackOffenses (facts : LiquorCase)
  | seizedGoods (facts : LiquorCase)
  | taxpaidRemaining (facts : LiquorCase)
  | improperPackage (facts : LiquorCase)
  | propertyForfeiture (facts : LiquorCase)
  | wineOffenses (facts : LiquorCase)
  | beerOffenses (facts : LiquorCase)
  | signOffenses (facts : LiquorCase)
  | spiritsArrears (facts : LiquorCase)
  | liquorAggravation (facts : LiquorCase)
  | liquorProperty (facts : LiquorCase)
  | liquorDisposal (facts : LiquorCase)
  deriving Repr, ToJson, FromJson

def alcoholSanctionsPlan : AlcoholSanctionsQuestion → Plan TradeEffect
  | .spiritsOffenses x => ⟨"US:5601",spiritsOffensesRows x⟩
  | .documentOffenses x => ⟨"US:5603",documentOffensesRows x⟩
  | .containerOffenses x => ⟨"US:5604",containerOffensesRows x⟩
  | .denaturedOffenses x => ⟨"US:5607",denaturedOffensesRows x⟩
  | .drawbackOffenses x => ⟨"US:5608",drawbackOffensesRows x⟩
  | .seizedGoods x => ⟨"US:5609",seizedGoodsRows x⟩
  | .taxpaidRemaining x => ⟨"US:5612",taxpaidRemainingRows x⟩
  | .improperPackage x => ⟨"US:5613",improperPackageRows x⟩
  | .propertyForfeiture x => ⟨"US:5615",propertyForfeitureRows x⟩
  | .wineOffenses x => ⟨"US:5661",wineOffensesRows x⟩
  | .beerOffenses x => ⟨"US:5674",beerOffensesRows x⟩
  | .signOffenses x => ⟨"US:5681",signOffensesRows x⟩
  | .spiritsArrears x => ⟨"US:5684",spiritsArrearsRows x⟩
  | .liquorAggravation x => ⟨"US:5685",liquorAggravationRows x⟩
  | .liquorProperty x => ⟨"US:5686",liquorPropertyRows x⟩
  | .liquorDisposal x => ⟨"US:5688",liquorDisposalRows x⟩

abbrev alcoholSanctionsRule := readPlan alcoholSanctionsPlan
theorem alcoholSanctions_cases (k : String) (x : AlcoholSanctionsQuestion) (v : Judgments TradeEffect) :
    resolve (alcoholSanctionsRule k) x = some v ↔ permits (alcoholSanctionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
