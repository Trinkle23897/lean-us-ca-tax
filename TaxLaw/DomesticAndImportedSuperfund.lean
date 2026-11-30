import TaxLaw.MarketEntries
import TaxLaw.ShippingTaxes
import TaxLaw.ManufacturerSaleRelief

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive Schedule4661 where
  | acetylene | benzene | butane | butylene | butadiene | ethylene
  | methane | naphthalene | propylene | toluene | xylene | ammonia
  | antimony | antimonyTrioxide | arsenic | arsenicTrioxide | bariumSulfide | bromine
  | cadmium | chlorine | chromium | chromite | potassiumDichromate | sodiumDichromate
  | cobalt | cupricSulfate | cupricOxide | cuprousOxide | hydrochloricAcid | hydrogenFluoride
  | leadOxide | mercury | nickel | phosphorus | stannousChloride | stannicChloride
  | zincChloride | zincSulfate | potassiumHydroxide | sodiumHydroxide | sulfuricAcid | nitricAcid
  | unlisted
  deriving Repr, DecidableEq, ToJson, FromJson

def centsPerShortTon : Schedule4661 → Nat
  | .potassiumHydroxide => 44
  | .nitricAcid => 48
  | .sulfuricAcid => 52
  | .sodiumHydroxide => 56
  | .hydrochloricAcid => 58
  | .chromite => 304
  | .potassiumDichromate => 338
  | .sodiumDichromate | .cupricSulfate => 374
  | .zincSulfate => 380
  | .stannicChloride => 424
  | .zincChloride => 444
  | .bariumSulfide => 460
  | .ammonia => 528
  | .chlorine => 540
  | .stannousChloride => 570
  | .arsenicTrioxide => 682
  | .methane => 688
  | .cupricOxide => 718
  | .antimonyTrioxide => 750
  | .cuprousOxide => 794
  | .leadOxide => 828
  | .hydrogenFluoride => 846
  | .antimony | .arsenic | .bromine | .cadmium | .chromium | .cobalt | .mercury | .nickel | .phosphorus => 890
  | .acetylene | .benzene | .butane | .butylene | .butadiene | .ethylene | .naphthalene | .propylene | .toluene | .xylene => 974
  | .unlisted => 0

inductive ChemicalPurpose where
  | fertilizer | fuel | animalFeed | exported | ordinary
  deriving Repr, DecidableEq, ToJson, FromJson
structure ChemicalAccount where
  substance : Schedule4661
  producedOrEnteredUS : Bool
  makerSaleOrUse : Bool
  poundsOrGasEquivalent : Nat
  fromCoalPounds : Nat := 0
  purpose : ChemicalPurpose := .ordinary
  qualifyingOwnUseSaleOrResale : Bool := false
  firstInconsistentDisposition : Bool := false
  butaneMethaneNonfuelUse : Bool := false
  methaneToAmmonia : Bool := false
  airControlByproduct : Bool := false
  transientAndUnremoved : Bool := false
  separatedXyleneNoBorder : Bool := false
  recycledUSSolidWaste : Bool := false
  requiredCorrectionUncompleted : Bool := false
  groundwaterComplianceTenYearsAndContinuing : Bool := false
  organicStillIntermediate : Bool := false
  endedIntermediate : Bool := false
  saleOrExchange : Bool := true
  inventoryExchange : Bool := false
  registrationsAndNotice : Bool := false
  taxPaidCents : Nat := 0
  actualPurposeStatusForRefund : Bool := false
  wouldOweOnNewChemicalCents : Option Nat := none
  exportedOrUsedInExported4672 : Bool := false
  evidenceInSixMonths : Bool := false
  exporterConsentOrRepaid : Bool := false
  exportClaimWithWaiverAndProof : Bool := false
  deriving Repr, ToJson, FromJson

def feedOrFertilizerEligible (c : ChemicalAccount) :=
  [Schedule4661.nitricAcid,.sulfuricAcid,.ammonia].contains c.substance ||
    (c.substance == .methane && c.methaneToAmmonia)
def specialChemicalUse (c : ChemicalAccount) : Bool :=
  match c.purpose with
  | .fertilizer | .animalFeed => feedOrFertilizerEligible c
  | .fuel => [Schedule4661.acetylene,.benzene,.butylene,.butadiene,.ethylene,.naphthalene,
      .propylene,.toluene,.xylene].contains c.substance
  | _ => false
def intermittentPresence (c : ChemicalAccount) :=
  c.transientAndUnremoved && [Schedule4661.bariumSulfide,.cupricSulfate,.cupricOxide,.cuprousOxide,
    .leadOxide,.zincChloride,.zincSulfate].contains c.substance
def recycledMetal (c : ChemicalAccount) :=
  [Schedule4661.chromium,.cobalt,.nickel].contains c.substance && c.recycledUSSolidWaste &&
   (!c.requiredCorrectionUncompleted || c.groundwaterComplianceTenYearsAndContinuing)
def intermediateSuspension (c : ChemicalAccount) := c.organicStillIntermediate &&
  !c.endedIntermediate && (!c.saleOrExchange || c.registrationsAndNotice)
def exchangedInventory (c : ChemicalAccount) := c.inventoryExchange && c.registrationsAndNotice
def chemicalExcepted (c : ChemicalAccount) :=
  (c.substance == .sulfuricAcid && c.airControlByproduct) ||
  (c.substance == .xylene && c.separatedXyleneNoBorder) ||
  intermittentPresence c || recycledMetal c || intermediateSuspension c || exchangedInventory c ||
  ((specialChemicalUse c || (c.purpose == .exported && c.evidenceInSixMonths)) &&
    c.qualifyingOwnUseSaleOrResale && !c.firstInconsistentDisposition)
def imposedChemical (c : ChemicalAccount) :=
  let useGas := c.substance == .methane || c.substance == .butane
  c.producedOrEnteredUS && centsPerShortTon c.substance > 0 &&
    (if useGas then c.butaneMethaneNonfuelUse
     else c.makerSaleOrUse || c.endedIntermediate || c.firstInconsistentDisposition) &&
    !chemicalExcepted c

def chemicalRefund (c : ChemicalAccount) : Nat :=
  let exported := c.exportedOrUsedInExported4672 &&
    (c.exporterConsentOrRepaid || c.exportClaimWithWaiverAndProof)
  let qualified := specialChemicalUse c && c.actualPurposeStatusForRefund
  if exported || qualified then c.taxPaidCents
  else min c.taxPaidCents (c.wouldOweOnNewChemicalCents.getD 0)

deriving instance Repr, ToJson, FromJson for SpecialExcise.Entry
structure EnvironmentalCase where
  eventDay : California.Date
  chemical : ChemicalAccount
  imported : SpecialExcise.Entry
  specialImportUse : ChemicalPurpose := .ordinary
  provenRefundOnImportCents : Nat := 0
  statutoryList : Bool := false
  taxableMaterialBpsByValue : Nat := 0
  taxableMaterialBpsByWeight : Nat := 0
  listRequestDate : Option California.Date := none
  deriving Repr, ToJson, FromJson
def superfundWindow (x : EnvironmentalCase) :=
  20220701 ≤ x.eventDay.stamp && x.eventDay.year ≤ 2031
def chemicalDue2000 (x : EnvironmentalCase) :=
  let c := x.chemical
  if !superfundWindow x || !imposedChemical c then 0 else
    centsPerShortTon c.substance*(c.poundsOrGasEquivalent-c.fromCoalPounds)
def importUseQualified (x : EnvironmentalCase) :=
  [ChemicalPurpose.fuel,.animalFeed,.fertilizer].contains x.specialImportUse
def substanceCents (x : EnvironmentalCase) :=
  if superfundWindow x && chemicalDue2000 x == 0 && !importUseQualified x then
    SpecialExcise.assessedTax x.imported else 0
def addTest (x : EnvironmentalCase) :=
  x.taxableMaterialBpsByValue > 2000 || x.taxableMaterialBpsByWeight > 2000

structure EnvironmentalDue where
  domesticCentsTimes2000 : Nat
  importCents : Nat
  domesticRefundCents : Nat
  importRefundCents : Nat
  weightOrValueTest : Bool
  listingDecisionBy : Option California.Date
  deriving Repr, DecidableEq, ToJson
def environmentalTax (x : EnvironmentalCase) : Option EnvironmentalDue := do
  guard (x.eventDay.valid && x.listRequestDate.all California.Date.valid &&
    x.chemical.fromCoalPounds ≤ x.chemical.poundsOrGasEquivalent &&
    x.taxableMaterialBpsByValue ≤ 10000 && x.taxableMaterialBpsByWeight ≤ 10000)
  return ⟨chemicalDue2000 x,substanceCents x,chemicalRefund x.chemical,
    if importUseQualified x then x.provenRefundOnImportCents else 0,
    addTest x,x.listRequestDate.map (California.Statute.plusDays 180)⟩

def industrialLevyRows (x : EnvironmentalCase) : TradeRows :=

  [[ratioIf (superfundWindow x) (chemicalDue2000 x) 200000],
   [ratioIf (imposedChemical x.chemical) (centsPerShortTon x.chemical.substance) 100],
   [valueIf (x.eventDay.year > 2031) 0]]

def industrialUsesRows (x : EnvironmentalCase) : TradeRows :=
  let c := x.chemical
  let reach := imposedChemical c
  let tax (b : Bool) := ratioIf b (chemicalDue2000 x) 200000
  let purpose (p : ChemicalPurpose) := tax (c.purpose == p && specialChemicalUse c)
  let relief (b : Bool) := valueIf (b && chemicalExcepted c) 0
  let credit (b : Bool) := ratioIf b (chemicalRefund c) 100
  let feed (s : Schedule4661) := tax (c.substance == s && c.purpose == .animalFeed && feedOrFertilizerEligible c)
  let shifted := tax c.firstInconsistentDisposition

  List.flatten
    [List.replicate 3 [tax reach],
     List.replicate 3 [tax c.producedOrEnteredUS],
     [[ratioIf reach (c.poundsOrGasEquivalent-c.fromCoalPounds : Nat) 2000],
      [ratioIf reach (c.poundsOrGasEquivalent-c.fromCoalPounds : Nat) 2000],
      [relief true],
      [tax (c.substance == .methane || c.substance == .butane)]],
     List.replicate 6 [purpose .fertilizer],
     [[shifted],
      [relief (c.airControlByproduct && c.substance == .sulfuricAcid)],
      [countIf true c.fromCoalPounds]],
     List.replicate 9 [purpose .fuel],
     [[shifted]],
     List.replicate 5 [relief (intermittentPresence c)],
     [[relief (c.substance == .xylene && c.separatedXyleneNoBorder)],
      [relief (recycledMetal c)]],
     List.replicate 6 [tax (c.recycledUSSolidWaste && c.requiredCorrectionUncompleted)],
     [[relief (recycledMetal c && c.groundwaterComplianceTenYearsAndContinuing)],
      [checkIf c.recycledUSSolidWaste "Solid Waste Disposal Act"],
      [purpose .animalFeed],
      [feed .nitricAcid],
      [feed .sulfuricAcid],
      [feed .ammonia],
      [feed .methane]],
     List.replicate 6 [purpose .animalFeed],
     [[shifted],
      [relief (intermediateSuspension c)]],
     List.replicate 3 [tax c.endedIntermediate],
     [[relief (intermediateSuspension c)],
      [relief (intermediateSuspension c)],
      [tax (c.makerSaleOrUse && !c.saleOrExchange)],
      [relief (exchangedInventory c)],
      [relief (exchangedInventory c)],
      [traceIf (exchangedInventory c) "Recipient deemed manufacturer"]],
     List.replicate 4 [relief (exchangedInventory c)],
     List.replicate 4 [credit c.wouldOweOnNewChemicalCents.isSome],
     List.replicate 4 [credit (c.purpose == .fertilizer)],
     List.replicate 4 [credit (c.purpose == .fuel)],
     List.replicate 4 [credit (c.purpose == .animalFeed)],
     [[relief (c.purpose == .exported && c.evidenceInSixMonths)],
      [relief (c.purpose == .exported && c.evidenceInSixMonths)]],
     List.replicate 5 [credit c.exportedOrUsedInExported4672],
     List.replicate 3 [credit (c.exportedOrUsedInExported4672 && c.exporterConsentOrRepaid)],
     List.replicate 3 [credit (c.exportedOrUsedInExported4672 && c.exportClaimWithWaiverAndProof)],
     [[checkIf c.exportedOrUsedInExported4672 "Regulatory export proof"],
      [traceIf reach "7652(a)(3) and (b)(3) inapplicable"]]]

def substanceLevyRows (x : EnvironmentalCase) : TradeRows :=
  let e := x.imported
  let tax (b : Bool) := ratioIf b (substanceCents x) 100

  [[tax e.importedAndSoldOrUsed],
   [tax e.establishedTaxCents.isSome],
   [tax (e.establishedTaxCents.isNone && e.prescribedFallbackCents.isNone)],
   [tax (e.establishedTaxCents.isNone && e.prescribedFallbackCents.isSome)],
   [valueIf (e.other4611or4661 || chemicalDue2000 x > 0) 0],
   [valueIf (importUseQualified x) 0],
   [valueIf (importUseQualified x) 0],
   [ratioIf (importUseQualified x) x.provenRefundOnImportCents 100],
   [valueIf (x.eventDay.year > 2031) 0]]

def listedSubstanceRows (x : EnvironmentalCase) : TradeRows :=
  let e := x.imported

  [[traceIf e.listedThenAndNotExcepted "Listed at actual sale or use"],
   [traceIf e.listedThenAndNotExcepted "Listed at actual sale or use"],
   [traceIf (x.statutoryList || addTest x) "Listing criterion met"],
   [traceIf x.statutoryList "Initial statutory list"],
   [traceIf (addTest x) "Over 20 percent, Treasury consultation and determination required"],
   [dateIf x.listRequestDate.isSome (California.Statute.plusDays 180 (x.listRequestDate.getD x.eventDay))],
   [traceIf x.statutoryList "Initial statutory list"],
   [traceIf (addTest x) "Over 20 percent, Treasury consultation and determination required"],
   [traceIf e.importedAndSoldOrUsed "Importer by US entry"],
   [traceIf e.importedAndSoldOrUsed "Importer by US entry"],
   [checkIf e.importedAndSoldOrUsed "4662(a) definitions"],
   [traceIf e.importedAndSoldOrUsed "7652(a)(3) and (b)(3) inapplicable"]]

def metalShipment : EnvironmentalCase :=
  {eventDay := ⟨2025,7,20⟩,
   chemical := {substance := .nickel,producedOrEnteredUS := true,makerSaleOrUse := true,poundsOrGasEquivalent := 1000},
   imported := ⟨true,true,false,none,none,15000⟩,taxableMaterialBpsByWeight := 2000}
def importValueCase : EnvironmentalCase :=
  {metalShipment with chemical := {metalShipment.chemical with substance := .unlisted}}
theorem single_import_levy :
    substanceCents metalShipment = 0 ∧ chemicalDue2000 metalShipment = 890000 ∧
    substanceCents importValueCase = 150000 ∧ !addTest metalShipment ∧
    addTest {metalShipment with taxableMaterialBpsByWeight := 2001} := by decide +kernel

def superfundDutyCalcRule (k : String) (x : EnvironmentalCase) : Option (Resolution EnvironmentalDue) := do
  guard (["US:4661","US:4662","US:4671","US:4672"].contains k)
  let r ← environmentalTax x
  return .onlyWhen true r r

theorem superfundDutyCalc_exact (k : String) (x : EnvironmentalCase) (r : EnvironmentalDue) :
    resolve (superfundDutyCalcRule k) x = some r ↔ permits (superfundDutyCalcRule k) x r :=
  prescribed_effect _ _ _

inductive SuperfundQuestion where
  | industrialLevy (facts : EnvironmentalCase)
  | industrialUses (facts : EnvironmentalCase)
  | substanceLevy (facts : EnvironmentalCase)
  | listedSubstance (facts : EnvironmentalCase)
  deriving Repr, ToJson, FromJson

def superfundDutyPlan : SuperfundQuestion → Plan TradeEffect
  | .industrialLevy x => ⟨"US:4661",industrialLevyRows x⟩
  | .industrialUses x => ⟨"US:4662",industrialUsesRows x⟩
  | .substanceLevy x => ⟨"US:4671",substanceLevyRows x⟩
  | .listedSubstance x => ⟨"US:4672",listedSubstanceRows x⟩

abbrev superfundDutyRule := readPlan superfundDutyPlan
theorem superfundDuty_cases (k : String) (x : SuperfundQuestion) (v : Judgments TradeEffect) :
    resolve (superfundDutyRule k) x = some v ↔ permits (superfundDutyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
