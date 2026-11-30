import TaxLaw.MarketEntries
import TaxLaw.OperationControls

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure PlantControls where
  spiritPlant : Bool := false
  wineCellar : Bool := false
  brewery : Bool := false
  industrial : Bool := false
  completionOfTransferredNonpotable : Bool := false
  production : Bool := false
  storage : Bool := false
  processing : Bool := false
  denaturing : Bool := false
  beginningSuspendingOrResuming : Bool := false
  effectiveWrittenNotice : Bool := false
  involuntaryAccident : Bool := false
  deposit : Bool := false
  taxDetermined : Bool := false
  exempt5214 : Bool := false
  authorized5223 : Bool := false
  controlledMaterial : Bool := false
  authorizedMaterial : Bool := false
  vinegarOperation : Bool := false
  exemptHouseholdOrCider : Bool := false
  receiptFromBondedWineOrLawfulBeer : Bool := false
  officialDuty : Bool := false
  keysRequired : Bool := false
  requiresAssistance : Bool := false
  businessHours : Bool := false
  regulationOrdered : Bool := false
  supervisedGauging : Bool := false
  keepingReturns : Bool := false
  requiredMonths : Nat := 0
  keptMonths : Nat := 0
  copiesAccessible : Bool := false
  detailedTrace : Bool := false
  waivedRecords : Bool := false
  permittedExactDurableCopies : Bool := false
  prosecutionWarranted : Bool := false
  deriving Repr, ToJson, FromJson
structure PlantObligations where
  entry : Bool
  businessRecordInspection : Bool
  assist : Bool
  meetsRecordTerms : Bool
  noticeRequired : Bool
  noticeMissing : Bool
  materialRestricted : Bool
  deriving Repr, DecidableEq, ToJson
def productionControl (x : PlantControls) : PlantObligations :=
  let checks := AlcoholLaw.officialControls
    (x.spiritPlant || x.vinegarOperation,x.officialDuty,x.businessHours,x.requiresAssistance)
  let recordsRequired := !x.waivedRecords && (x.spiritPlant || x.brewery || x.wineCellar || x.keepingReturns)
  let kept := AlcoholLaw.recordsKept x.requiredMonths x.keptMonths x.detailedTrace
    (x.keepingReturns || x.permittedExactDurableCopies) x.copiesAccessible
  let notice := x.spiritPlant && x.beginningSuspendingOrResuming && !x.involuntaryAccident
  ⟨checks.1,checks.2.1,checks.2.2,!recordsRequired || kept, notice,notice && !x.effectiveWrittenNotice,
   x.controlledMaterial && !x.authorizedMaterial⟩
def dutiesOfPlant (x : PlantControls) := some (productionControl x)
def nightInspection : PlantControls :=
  {spiritPlant := true, production := true, storage := true,officialDuty := true,requiresAssistance := true}
theorem inspection_right_differs_by_object :
    (productionControl nightInspection).entry &&
      (productionControl nightInspection).assist && !(productionControl nightInspection).businessRecordInspection :=
  by decide +kernel

def regulatedOperationRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant
  let atPlant (s : String) := traceIf dsp s
  let act (b : Bool) (s : String) := traceIf (b && dsp) s

  [[atPlant "Comply with authorized operations"],
   [traceIf x.industrial "Industrial revenue regulations",act x.completionOfTransferredNonpotable "Production at bonded plant"],
   [act x.regulationOrdered "Prescribed hours"],
   [act x.regulationOrdered "Authorized identification requirements"]]

def officerAccessRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant
  let v := productionControl x
  let act (b : Bool) (s : String) := traceIf (b && dsp) s

  [[act x.keysRequired "Supply keys"],
   [traceIf v.entry "Entry including outside business hours"],
   [traceIf v.assist "Facilities, opening and assistance required"],
   [traceIf v.entry "Statutory examination authority"],
   [checkIf true "5687"]]

def officialMeasurementRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant
  let act (b : Bool) (s : String) := traceIf (b && dsp) s

  [[act x.regulationOrdered "Gauging and tax measurement"],
   [act x.regulationOrdered "Gauging and tax measurement"],
   [act x.supervisedGauging "At proprietor expense"]]

def spiritRecordsRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant
  let v := productionControl x
  let records (b : Bool) (s : String) := traceIf (dsp && b && !x.waivedRecords) s

  List.flatten
    [[[records true "Maintain prescribed records"]],
     List.replicate 4 [records x.production "Materials, receipts, use, production quantities"],
     List.replicate 4 [records x.storage "Entries, removals, purposes, returns"],
     List.replicate 4 [records x.denaturing "Inputs, quantities and disposition"],
     List.replicate 4 [records x.processing "Transfers, packaging, removal"],
     [[records true "Maintain prescribed records"],
      [records true "Render prescribed reports"],
      [countIf v.businessRecordInspection x.requiredMonths],
      [checkIf (!v.meetsRecordTerms) "5603 and 5615(5)"]]]

def productionEntryRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant
  let act (b : Bool) (s : String) := traceIf (b && dsp) s

  [[act x.production "Gauge and record within reasonable time"],
   [act x.deposit "Storage or processing entry"],
   [act x.taxDetermined "Tax determination entry"],
   [act x.exempt5214 "5214 entry"],
   [act x.authorized5223 "5223 entry"]]

def operatingNoticeRows (x : PlantControls) : TradeRows :=
  let v := productionControl x

  [[traceIf v.noticeRequired "Give dated written notice before operation", traceIf v.noticeMissing "Operation blocked"],
   [checkIf v.noticeMissing "5601(a)(14) and 5615(3)"]]

def materialAuthorityRows (x : PlantControls) : TradeRows :=
  let v := productionControl x
  let material (b : Bool) := traceIf (x.authorizedMaterial && b) "Authorized material category"

  List.flatten
    [[[traceIf v.materialRestricted "Unauthorized production, removal or use"],
      [material true],
      [material x.vinegarOperation],
      [material (x.brewery || x.wineCellar)],
      [material x.exemptHouseholdOrCider],
      [material x.vinegarOperation]],
     List.replicate 3 [material x.receiptFromBondedWineOrLawfulBeer],
     [[material x.exemptHouseholdOrCider],
      [material x.regulationOrdered],
      [checkIf v.materialRestricted "5601(a)(7), 5601(a)(8), and 5615(4)"]]]

def industrialReferencesRows (x : PlantControls) : TradeRows :=


  [[checkIf (x.industrial || x.denaturing) "5214(a)(1)"],
   [checkIf (x.industrial || x.denaturing) "5271"]]

def cellarIdentificationRows (x : PlantControls) : TradeRows :=


  [[traceIf x.wineCellar "Secure, gauge and identify"],
   [traceIf x.wineCellar "Marked removal containers"]]

def breweryRecordsRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant
  let records (b : Bool) (s : String) := traceIf (dsp && b && !x.waivedRecords) s

  [[traceIf (x.brewery && !x.waivedRecords) "Keep prescribed records"],
   [traceIf (x.brewery && !x.waivedRecords) "Accurate transaction and operations returns"]]

def assignedRevenueRows (x : PlantControls) : TradeRows :=
  let dsp := x.spiritPlant

  [[traceIf (dsp || x.brewery || x.wineCellar || x.vinegarOperation) "Treasury may assign officers"],
   [traceIf (dsp || x.brewery || x.wineCellar || x.vinegarOperation) "Treasury may assign officers"]]

def chapterRecordsRows (x : PlantControls) : TradeRows :=
  let v := productionControl x

  [[traceIf (!v.meetsRecordTerms) "Recordkeeping requirements unmet"],
   [traceIf x.waivedRecords "Administrative waiver excludes tax payment"],
   [traceIf (x.permittedExactDurableCopies && x.copiesAccessible) "Authorized durable copies as originals"]]

def revenueProsecutionRows (x : PlantControls) : TradeRows :=


  [[traceIf x.prosecutionWarranted "Report to district US Attorney"],
   [checkIf x.prosecutionWarranted "Federal Rules of Criminal Procedure"]]

def plantControlsCalcRule (k : String) (x : PlantControls) : Option (Resolution PlantObligations) := do
  guard (["US:5201","US:5203","US:5204","US:5207","US:5211","US:5221","US:5222","US:5244","US:5368","US:5415","US:5553","US:5555","US:5557"].contains k)
  let r ← dutiesOfPlant x
  return .onlyWhen true r r

theorem plantControlsCalc_exact (k : String) (x : PlantControls) (r : PlantObligations) :
    resolve (plantControlsCalcRule k) x = some r ↔ permits (plantControlsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PlantControlsQuestion where
  | regulatedOperation (facts : PlantControls)
  | officerAccess (facts : PlantControls)
  | officialMeasurement (facts : PlantControls)
  | spiritRecords (facts : PlantControls)
  | productionEntry (facts : PlantControls)
  | operatingNotice (facts : PlantControls)
  | materialAuthority (facts : PlantControls)
  | industrialReferences (facts : PlantControls)
  | cellarIdentification (facts : PlantControls)
  | breweryRecords (facts : PlantControls)
  | assignedRevenue (facts : PlantControls)
  | chapterRecords (facts : PlantControls)
  | revenueProsecution (facts : PlantControls)
  deriving Repr, ToJson, FromJson

def plantControlsPlan : PlantControlsQuestion → Plan TradeEffect
  | .regulatedOperation x => ⟨"US:5201",regulatedOperationRows x⟩
  | .officerAccess x => ⟨"US:5203",officerAccessRows x⟩
  | .officialMeasurement x => ⟨"US:5204",officialMeasurementRows x⟩
  | .spiritRecords x => ⟨"US:5207",spiritRecordsRows x⟩
  | .productionEntry x => ⟨"US:5211",productionEntryRows x⟩
  | .operatingNotice x => ⟨"US:5221",operatingNoticeRows x⟩
  | .materialAuthority x => ⟨"US:5222",materialAuthorityRows x⟩
  | .industrialReferences x => ⟨"US:5244",industrialReferencesRows x⟩
  | .cellarIdentification x => ⟨"US:5368",cellarIdentificationRows x⟩
  | .breweryRecords x => ⟨"US:5415",breweryRecordsRows x⟩
  | .assignedRevenue x => ⟨"US:5553",assignedRevenueRows x⟩
  | .chapterRecords x => ⟨"US:5555",chapterRecordsRows x⟩
  | .revenueProsecution x => ⟨"US:5557",revenueProsecutionRows x⟩

abbrev plantControlsRule := readPlan plantControlsPlan
theorem plantControls_cases (k : String) (x : PlantControlsQuestion) (v : Judgments TradeEffect) :
    resolve (plantControlsRule k) x = some v ↔ permits (plantControlsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
