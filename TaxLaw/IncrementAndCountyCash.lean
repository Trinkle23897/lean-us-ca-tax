import TaxLaw.CountyAgencyShares
import TaxLaw.CountyFactor
import TaxLaw.DeemedFactors

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure OpeningShares where
  fiscalStart : Nat
  allRevenue : Nat
  priorAreaAdjustedLocal : Nat
  areaAssistance : Nat
  countyAdjustedLocal : Nat
  countyAssistance : Nat
  schoolAllPrior : Nat
  thisSchoolPrior : Nat
  priorUtilityTaxRepealDate : Option Date
  propertyTaxesThreeYears : Nat
  utilityTaxesThreeYears : Nat
  deriving Repr, ToJson, FromJson

def incomingPropertyShares (q : OpeningShares) : List Finding :=
  let first := q.fiscalStart == 1979
  let recompute := q.fiscalStart ≥ 1978 && q.priorUtilityTaxRepealDate.any (fun d => d.valid && d.stamp < 19771231)
  let schools := q.schoolAllPrior-q.countyAssistance
  [instructionIf first "1979–80 opening apportionment subject to section 33670.",
   amountIf first (q.priorAreaAdjustedLocal + q.areaAssistance) ++ instructionIf first "Use adjusted 1978 area allocation and area state payments.",
   shareIf first (schools*q.thisSchoolPrior) q.schoolAllPrior ++ instructionIf first "Then allocate among school areas under section 96.5.",
   balanceIf first ((q.allRevenue : Int) - q.countyAdjustedLocal - q.countyAssistance - schools) ++ instructionIf first "Allocate difference under section 96.5.",
   amountIf recompute (q.propertyTaxesThreeYears + q.utilityTaxesThreeYears) ++ instructionIf recompute "For each of 1975–78 include repealed city utility users tax when recomputing initial base."]

structure PriorAreaMethod where
  fiscalStart : Nat
  ordinaryAfterRequiredAdjustments : Bool
  area : Allot.Position
  annualIncrementAssigned : Int
  completedControllerAuditResolved : Bool
  knowingGuidelineDeparture : Bool
  controllerDisagrees : Bool
  adjustment : Option Allot.Correction
  deriving Repr, ToJson, FromJson

def correctionByAudit (x : PriorAreaMethod) : Option Allot.Corrected := do
  guard (!x.completedControllerAuditResolved && !(x.knowingGuidelineDeparture && x.controllerDisagrees))
  let q ← x.adjustment
  (Allot.applyAudit q).toOption

def priorMethodReview (q : PriorAreaMethod) : List Finding :=
  let applies := q.fiscalStart >= 1980 && q.ordinaryAfterRequiredAdjustments
  let agreed := !(q.knowingGuidelineDeparture && q.controllerDisagrees)
  let corrected := correctionByAudit q
  let adjustment := corrected.bind (·.ceilingBackDollars)
  let next := corrected.bind (·.newMethodFromFiscalYear)
  let stretch := corrected.any (·.equalInstallmentsWithinThreeYears)
  [instructionIf applies "Allocate subject to articles 3–4, redevelopment and Government Code 53395.8.",
   balanceIf applies (Allot.carried q.area) ++ instructionIf applies "Carry prior jurisdiction amount adjusted under sections 99 and 99.02.",
   balanceIf applies (Allot.projected q.area q.annualIncrementAssigned) ++ instructionIf applies "Add share of difference under section 96.5.",
   amountIf applies q.area.supplementalPrior ++ instructionIf applies "Remove supplemental receipts before carry.",
   instructionIf q.completedControllerAuditResolved "Completed controller audit with all findings resolved establishes correctness.",
   instructionIf true "Statutory implementing guidelines adopted as regulations govern pending legislative or judicial clarification.",
   instructionIf q.knowingGuidelineDeparture "Tell Controller reasons for knowing departure." ++ instructionIf (!agreed) "Controller objection displaces paragraph (3).",
   optionalAmount adjustment ++ instructionIf stretch "Use equal increments within three fiscal years." ++ instructionIf (adjustment.isSome && !stretch) "Negotiated school or ERAF reallocation." ++ reviewIf (agreed && !q.completedControllerAuditResolved && q.adjustment.isSome && corrected.isNone) "Verify statutory exceptions and dates against cumulative one percent cap.",
   countIf next.isSome (next.getD 0) ++ instructionIf next.isSome "Apply corrected method the fiscal year after determination."]

structure AreaIncrement where
  area : Allot.Change
  totalCountyMovement : Int
  equalizedRevenue : Nat
  baseAllocation : Nat
  position : Allot.Position
  priorFactorsApply : Bool
  deriving Repr, ToJson, FromJson

def signedShare (valid : Bool) (top bottom : Int) : Finding :=
  instructionIf (valid && top * bottom < 0) "Apply the amount as a decrease." ++
  shareIf valid top.natAbs bottom.natAbs ++
  reviewIf (valid && bottom == 0) "Resolve the zero allocation denominator."

def propertyGrowth (q : AreaIncrement) : List Finding :=
  let c := q.area
  let p := q.position
  let mv := Allot.movement c
  let total := q.totalCountyMovement
  let difference := (q.equalizedRevenue:Int)-q.baseAllocation
  let from22 := c.fiscal ≥ 2022
  let valid := c.fiscal >= 1979 && (!from22 ||
    (c.beforeAircraftIncluded <= c.beforeRoll && c.currentAircraftIncluded <= c.currentRoll))
  let ordinary := q.priorFactorsApply && p.mapFiled && p.adjustedGrowthPPM <= 1000000
  let history := (c.fiscal == 1984 || c.fiscal == 1985 || c.fiscal == 1989) && !q.priorFactorsApply
  [instructionIf valid "Allocate annual increment subject to section 33670(b), section 99 and section 99.02.",
   signedShare valid mv 100 ++ reviewIf (!valid) "Verify fiscal year and aircraft already included on both rolls.",
   amountIf (valid && from22) (c.currentRoll-c.currentAircraftIncluded),
   amountIf (valid && c.fiscal == 2022) (c.beforeRoll-c.beforeAircraftIncluded) ++ instructionIf (valid && c.fiscal == 2022) "Remove aircraft from comparison roll solely to compute 2022–23 increment.",
   ratioIf valid mv.natAbs total.natAbs ++ instructionIf (valid && mv*total < 0) "Negative area weight.",
   balanceIf valid difference,
   signedShare valid (difference*mv) total,
   signedShare (valid && ordinary) (difference*mv*p.adjustedGrowthPPM) (total*1000000) ++ instructionIf history "Apply named former section exception for 1984, 1985 or 1989 instead of adjusted prior proportions.",
   amountIf (valid && !p.mapFiled) 0 ++ instructionIf (valid && !p.mapFiled) "Failure to file boundary map by January 1 precludes following year's increment.",
   instructionIf (c.fiscal == 1993 || c.fiscal == 1998) "Use article 3 modifications of prior 96.1 allocations."]

structure CollectionWeights where
  fiscalStart : Nat
  factorYear : Nat
  priorYearReceipts : Bool
  exception9621or9622 : Bool
  adjustedSharesByArea : List Nat
  countyAllShares : Nat
  actualCollections : Nat
  areaMethod : Bool
  deriving Repr, ToJson, FromJson

def factorReceipts (q : CollectionWeights) : List Finding :=
  let prior := q.fiscalStart >= 1980 && q.priorYearReceipts
  let requiredYear := if prior then q.fiscalStart-1 else q.fiscalStart
  let base := q.adjustedSharesByArea.sum
  let useIt := !q.exception9621or9622 && requiredYear == q.factorYear &&
                q.countyAllShares > 0 && base <= q.countyAllShares
  [instructionIf q.exception9621or9622 "Special statutory factor controls." ++ reviewIf (!q.exception9621or9622 && !useIt) "Verify applicable factor year, county total and adjusted weights.",
   instructionIf useIt "Combine base and growth for each jurisdiction and area with adjustments under sections 99, 99.2 and 96.5(e).",
   amountIf useIt base,
   ratioIf useIt base q.countyAllShares ++ shareIf useIt (base*q.actualCollections) q.countyAllShares,
   countIf prior requiredYear,
   instructionIf q.areaMethod "Area-by-area apportionment permitted. Use matched area collections and totals."]

def rollCashBoth (q : Allot.StateShare) (selected : Nat) (added : RollDistribution) :
    Option (Nat × Nat × Nat) := do
  guard (added.register.fiscalStart == 2025 && !added.currentRollFromEventThroughMay1984)
  guard (added.register.periodClose.valid && Supp.fiscal added.register.periodClose == 2025)
  guard (q.agencies.all (fun a => Allot.localAgency a.role || Allot.education a.role))
  let period ← (Allot.collect q).toOption
  let pairs := q.agencies.zip period.agencies
  let other := pairs.filter fun r => Allot.localAgency r.1.role ||
    r.1.role == .superintendent || r.1.role == .college
  let row ← other[selected]?
  let role ← match row.1.role with
    | .city => some SupplementalAgency.city
    | .county => some .county
    | .special => some .special
    | .college | .superintendent => some .collegeOrSuperintendent
    | _ => none
  let next := {added.register with
    entityFactorsCommonDenominator := period.distributableLevy
    entityWeights := other.map (fun p => p.2.entitlement)}
  let fraction ← rollPayment {added with register := next, agency := role, index := selected}
  return (row.2.cashToJurisdiction,fraction.1,fraction.2)

structure CountyCashExample where
  base : Allot.StateShare
  payee : Nat
  supplemental : RollDistribution
  deriving Repr, ToJson, FromJson

structure ReceiptsAcrossRolls where
  regularNetOfAdminDebit : Nat
  supplementalNumerator : Nat
  supplementalDenominator : Nat
  deriving Repr, ToJson, DecidableEq

open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def countyBothRollsRule (k : String) (q : CountyCashExample) : Option (Resolution ReceiptsAcrossRolls) := do
  guard (["96.1","96.2","96.5","75.70"].contains k)
  let (cash,n,d) ← rollCashBoth q.base q.payee q.supplemental
  let v := ReceiptsAcrossRolls.mk cash n d
  return .onlyWhen true v v

theorem countyBothRolls_cases (k : String) (q : CountyCashExample) (v : ReceiptsAcrossRolls) :
    resolve (countyBothRollsRule k) q = some v ↔ permits (countyBothRollsRule k) q v :=
  prescribed_effect _ _ _

def cityReceivesTwoShares (air : Nat) : CountyCashExample :=
  let x := countyCostShare false
  let q := {x with register := {x.register with basicAfter7560 := 11000, hsc33670 := 0}}
  ⟨Allot.towns air false,1,q⟩

def assignedCash (air : Nat) :=
  let q := cityReceivesTwoShares air
  (rollCashBoth q.base q.payee q.supplemental).map fun (base,num,den) =>
    (base, num/den, num%den)

theorem county_cash_and_supplement_exclude_aircraft :
    assignedCash 0 = some (249200,2800,0) ∧ assignedCash 2000000 = assignedCash 0 := by decide +kernel

def workedAuditMethod (dispute : Bool) : PriorAreaMethod :=
  ⟨2025,true,⟨46000,2500,-1500,300000,true⟩,150000,false,true,dispute,some (Allot.correctRoll false)⟩

theorem controller_disagreement_displaces_correction_limit :
    ((correctionByAudit (workedAuditMethod false)).bind (·.ceilingBackDollars)) = some 21000 ∧
    correctionByAudit (workedAuditMethod true) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
