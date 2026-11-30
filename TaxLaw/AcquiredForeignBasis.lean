import TaxLaw.Cooperation
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

inductive AssetEntry where
  | purchase338 | foreignStockOrDisregarded | partnership754 | specifiedByRegulation
  deriving Repr, DecidableEq, ToJson, FromJson
structure AcquiredBasis where
  before : Nat
  after : Nat
  priorRecovery : Int
  currentRecovery : Int
  fullyDisposedNow : Bool
  previouslyDisposed : Bool
  deriving Repr, ToJson, FromJson
def basisGap (a : AcquiredBasis) := (a.after:Int)-a.before
def currentGap (a : AcquiredBasis) :=
  if a.previouslyDisposed then 0
  else if a.fullyDisposedNow then basisGap a - a.priorRecovery else a.currentRecovery
def plausibleGapRecovery (a : AcquiredBasis) :=
  let b := basisGap a
  let y := currentGap a
  !(a.fullyDisposedNow && a.previouslyDisposed) &&
    (if a.previouslyDisposed then a.priorRecovery == b && a.currentRecovery == 0
     else if b ≥ 0 then 0 ≤ a.priorRecovery && 0 ≤ y && a.priorRecovery+y ≤ b
     else a.priorRecovery ≤ 0 && y ≤ 0 && b ≤ a.priorRecovery+y)
structure OverseasAcquisition where
  source : AssetEntry
  relevantAssets : List AcquiredBasis
  priorAggregateCarry : Int
  affectedForeignTax : Nat
  substantiatedAllocableIncome : Option Int
  highestMarginalBP : Nat
  foreignCorporationPays : Bool
  onePayorAndCategoryNoSpecialAdjustments : Bool
  deriving Repr, ToJson, FromJson
def aggregateGap (x : OverseasAcquisition) := x.priorAggregateCarry+(x.relevantAssets.map currentGap).sum
def foreignBase901m (x : OverseasAcquisition) : Rat :=
  match x.substantiatedAllocableIncome with
  | some a => a
  | none => 10000*(x.affectedForeignTax:Rat)/x.highestMarginalBP
def coveredAcquisitionReady (x : OverseasAcquisition) :=
  x.onePayorAndCategoryNoSpecialAdjustments &&
    (x.substantiatedAllocableIncome.isSome || x.highestMarginalBP > 0) &&
    x.relevantAssets.all plausibleGapRecovery
-- Isolate one payor, tax and separate category, no foreign country
-- creditable tax offsets. Keep signed differences before aggregation.
def fractionDisqualified (x : OverseasAcquisition) : Rat :=
  let income := foreignBase901m x
  if income ≤ 0 then 0 else min 1 ((aggregateGap x).toNat/income)
def acquisitionTaxDenied (x : OverseasAcquisition) :=
  let q := fractionDisqualified x
  Markets.scaled x.affectedForeignTax q.num.toNat q.den
def carryBasisDifference (x : OverseasAcquisition) : Rat :=
  let signed := (aggregateGap x:Rat)
  if fractionDisqualified x == 0 || x.affectedForeignTax == 0 then signed
  else max 0 (signed - foreignBase901m x)

def coveredAcquisitionRows (a : Option OverseasAcquisition) : List Finding :=
  let ok := a.any coveredAcquisitionReady
  let how := fun k => ok && a.any (fun q => q.source == k)
  let v := amountIf ok ((a.map acquisitionTaxDenied).getD 0)
  let r := (a.map fractionDisqualified).getD 0
  let income := (a.map foreignBase901m).getD 0
  let next := (a.map carryBasisDifference).getD 0
  let assets := (a.map (·.relevantAssets)).getD []
  let sale := assets.filter (·.fullyDisposedNow)
  let tell := instructionIf ok
  [v ++ reviewIf (a.isSome && !ok) "Verify basis recovery, disposition treatment, foreign income and payor-specific regulations.",
   v,instructionIf (ok && a.any (·.foreignCorporationPays)) "Exclude from deemed-paid computation.",
   tell "Covered asset acquisition.",instructionIf (how .purchase338) "Qualified purchase with §338 election.",
   instructionIf (how .foreignStockOrDisregarded) "Mismatched transaction.",
   instructionIf (how .foreignStockOrDisregarded) "U.S. asset acquisition.",
   instructionIf (how .foreignStockOrDisregarded) "Foreign stock acquisition or disregarded transaction.",
   instructionIf (how .partnership754) "Partnership interest with active §754 election.",
   instructionIf (how .specifiedByRegulation) "Other prescribed transaction.",
   tell "Compute per tax and separate category.",ratioIf ok r.num.toNat r.den,
   amountIf ok ((a.map aggregateGap).getD 0).toNat,
   shareIf ok income.num.toNat income.den ++ tell "If unsubstantiated, divide affected tax by the highest applicable rate.",
   tell "Track annual recovery.",balanceIf ok ((assets.filter (fun t => !t.fullyDisposedNow)).map currentGap).sum,
   countIf ok sale.length,balanceIf ok (sale.map currentGap).sum,
   countIf ok (assets.filter (·.previouslyDisposed)).length,balanceIf ok (assets.map basisGap).sum,
   amountIf ok (assets.map (·.after)).sum,amountIf ok (assets.map (·.before)).sum,
   balanceIf ok ((assets.filter (fun t => t.after < t.before)).map basisGap).sum,
   instructionIf (how .purchase338) "Measure at close of acquisition date.",
   countIf ok assets.length,amountIf ok ((a.map (·.affectedForeignTax)).getD 0),
   tell "Disapply §§275 and 78 to this denied credit.",
   tell s!"Carry {next.num}/{next.den} of aggregate basis difference. Apply applicable elections and exceptions."]

def basisPurchase : OverseasAcquisition :=
  ⟨.purchase338,[⟨200000,360000,60000,30000,false,false⟩,⟨70000,45000,-15000,0,true,false⟩],
   0,20000,some 80000,2500,false,true⟩
theorem signed_basis_disqualification :
    acquisitionTaxDenied basisPurchase = 5000 ∧
    acquisitionTaxDenied {basisPurchase with substantiatedAllocableIncome := none} = 5000 ∧
    acquisitionTaxDenied {basisPurchase with priorAggregateCarry := -26000} = 0 ∧
    carryBasisDifference {basisPurchase with priorAggregateCarry := -26000} = -6000 ∧
    carryBasisDifference {basisPurchase with priorAggregateCarry := 90000} = 30000 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
