import TaxLaw.CompanyBusinessTests
import TaxLaw.LocalBusinessLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CarryLaw (SpecialProgram localElection Situs useHere qualifyAtSource)
open Loss (Factors apportioned lastLocal sourceEligible)
open California (Date)

def electedNOLRows (co : Bool) (x : SpecialProgram) : List Finding :=
  let r := localElection co x
  [instructionIf r.irrevocable "Use the selected qualified-taxpayer loss rules.",
   instructionIf r.disregardOrdinaryYearBarAndPercentage "Displace the general loss-year bar.",
   ratioIf r.disregardOrdinaryYearBarAndPercentage 1 1] ++
  (if co then
    [instructionIf r.corporateBAndCDisplaced "Displace federal §172(b)(1)(B) and (C)." ++
       instructionIf r.oldJUsesAandB "Use (A) and (B) for recognized former (J) losses.",
     instructionIf r.apply25108 "Compute at the member level under §25108."]
   else []) ++
  [instructionIf r.irrevocable "Retain the irrevocable election on the timely original loss-year return." ++
    reviewIf (!r.irrevocable && x.eligibleNowOrUnder20141130Text) "Establish timely filing and attached statement.",
   instructionIf r.preservePre1997 "Apply the previously elected pre-1997 provisions to this balance."]

structure ProgramLoss where
  localUse : Situs
  originalBeforeArea : Nat
  originalFactors : Factors
  absorbedBefore : Nat
  otherEligibleProgram : Bool
  areaDesignationEnded : Bool
  first7102 : Option Date := none
  first7104 : Option Date := none
  deriving Repr, FromJson, ToJson

def exclusionAgrees (x : ProgramLoss) :=
  x.first7102.all Date.valid && x.first7104.all Date.valid &&
  CarryLaw.exclusion (x.first7102.map Date.stamp,x.first7104.map Date.stamp) ==
    (x.localUse.source.exclusionEffective.map Date.stamp)

def excludedAreaConsistent (farm : Bool) (x : ProgramLoss) := farm || exclusionAgrees x

def designatedUse (co farm : Bool) (x : ProgramLoss) : Option (Nat × Nat) := do
  let q := x.localUse
  if !excludedAreaConsistent farm x then none else
    let original ← apportioned x.originalBeforeArea x.originalFactors
    if x.absorbedBefore + q.originalAreaUnused != original then none
    else useHere co farm q

def areaLossRows (co farm : Bool) (x : ProgramLoss) : List Finding :=
  let q := x.localUse
  let z := q.source
  let same := z.company == co && z.area == (if farm then .affectedFarm else .larz)
  let qualified := same && sourceEligible z && excludedAreaConsistent farm x
  let bank := co && !farm && z.financial585or586or593
  let use := designatedUse co farm x
  let orig := apportioned x.originalBeforeArea x.originalFactors
  let f := q.factorsThisYear
  let income := apportioned q.totalCaliforniaActivityIncome f
  let continuing := qualified && z.starts.year < q.year &&
    q.year ≤ lastLocal z + q.verifiedExtraYears
  let present := continuing && income.isSome
  let continuation := instructionIf (continuing && x.areaDesignationEnded)
    "Retain the original area for measuring income and allowable carry."
  let selection := z.originalReturnsDesignateOnlySameProgram
  [instructionIf qualified "Qualified taxpayer in the specified business and area.",
   countIf (qualified && !bank) (lastLocal z) ++ amountIf (qualified && q.year<z.starts.year) 0] ++
  (if farm then [instructionIf qualified "Use the affected farming area for both years."]
   else if co then
    [countIf (qualified && bank) 5 ++ instructionIf (qualified && bank)
      "Financial-institution rule displaces §24416.1(b)."]
   else []) ++
  [amountIf (qualified && orig.isSome) (orig.getD 0),
   ratioIf (qualified && orig.isSome)
     (x.originalFactors.propertyThere*x.originalFactors.payrollCA +
       x.originalFactors.payrollThere*x.originalFactors.propertyCA)
     (2*x.originalFactors.propertyCA*x.originalFactors.payrollCA),
   instructionIf qualified "Substitute the designated area for the state in the geographic limit.",
   optionalAmount (use.map Prod.snd) ++ reviewIf (same && use.isNone)
      "Check area dates, both denominators and prior use of the area loss."] ++
  (if farm then [] else [continuation]) ++
  [amountIf continuing q.totalCaliforniaActivityIncome,
   amountIf present (income.getD 0),
   ratioIf present f.propertyThere f.propertyCA, ratioIf present f.payrollThere f.payrollCA] ++
  (if farm then [continuation]
   else [countIf qualified z.lastYearEndingBeforeExpiration,
     optionalDate z.exclusionEffective ++
       amountIf (continuing && z.exclusionEffective.isSome) q.originalAreaUnused]) ++
  [instructionIf (same && selection) "Designate this program on each original return.",
   instructionIf (same && x.otherEligibleProgram) "Select one program for this loss year.",
   amountIf (qualified && selection && orig.isSome) (orig.getD 0)] ++
  if farm then
    [instructionIf (qualifyAtSource co farm q)
       "Department of Food and Agriculture confirmed the cause of this loss.",
     instructionIf same "Apply the Title 3 definitions.",
     instructionIf same "Department may prescribe implementing regulations.",
     countIf (same && (z.starts.year == 2001 || z.starts.year == 2002)) z.starts.year]
  else [dateIf same ⟨1998,12,1⟩ ++ amountIf (continuing && z.starts.stamp < 19981201)
         q.originalAreaUnused]

def samePlaceExample (co farm : Bool) : ProgramLoss :=
  { localUse := CarryLaw.localFarm co farm, originalBeforeArea := 120000,
    originalFactors := ⟨15000,50000,10000,50000⟩, absorbedBefore := 8000,
    otherEligibleProgram := true, areaDesignationEnded := true }

theorem situs_and_balance_both_required :
    let p := samePlaceExample false true
    let site := {p.localUse with affectedFarmConfirmedThisYearByAgency := false}
    designatedUse false true p = some (2010,20000) ∧
    designatedUse false true {p with absorbedBefore := 7999} = none ∧
    designatedUse false true {p with localUse := site} = some (0,0) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
