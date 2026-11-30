import TaxLaw.FuelExemptionJudgments
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure FederalFuelCut where
  effective : Date
  beforeMills : Nat
  afterMills : Nat
  correspondingHighwayAndGuidewayAllocationCut : Bool
  exemptAtCutMilliGallons : Nat
  deriving Repr, ToJson, FromJson
def federalCutApplies (d : Date) (q : FederalFuelCut) :=
  d.valid && q.effective.valid && d.stamp ≥ q.effective.stamp && q.beforeMills > q.afterMills
def fuelBaseAfterCut (diesel : Bool) (d : Date) (q : FederalFuelCut) :=
  FuelSale.reduction diesel (federalCutApplies d q) q.correspondingHighwayAndGuidewayAllocationCut
    q.afterMills (160+q.beforeMills)
theorem allocations_and_thresholds :
    let d : Date := ⟨2025,7,1⟩
    let cut : FederalFuelCut := ⟨d,180,90,true,0⟩
    fuelBaseAfterCut false d cut = none ∧
    fuelBaseAfterCut false d {cut with afterMills := 89} = some 181 ∧
    fuelBaseAfterCut true d cut = some 250 ∧
    fuelBaseAfterCut true d {cut with correspondingHighwayAndGuidewayAllocationCut := false} = none ∧
    fuelBaseAfterCut true ⟨2025,6,30⟩ cut = none := by decide +kernel

def fuelFiscalYear (day : Date) := if day.month < 7 then day.year - 1 else day.year
def fuelIndexWindow (year : Nat) : Date × Date :=
  (⟨if year == 2020 then 2017 else year-2,11,1⟩,⟨year-1,11,1⟩)
inductive IndexedComponent where
  | basic | salesTaxSwap | roads
  deriving DecidableEq, Repr, ToJson, FromJson
structure AnnualFuelIndex where
  component : IndexedComponent
  priorIndexedMills : Nat
  enactment : Option Date
  applicableUnindexedChangeMills : Int
  firstFinanceIndex : Nat
  lastFinanceIndex : Nat
  deriving Repr, ToJson, FromJson
def applicableFuelBill (diesel : Bool) (year : Nat) (x : AnnualFuelIndex) :=
  x.enactment.any (fun d => d.valid && d.stamp > 20170701 && d.stamp ≤ year*10000+701) &&
  (diesel || x.applicableUnindexedChangeMills > 0)
def reindexComponent (p : ExciseLiquid) (year : Nat) (x : AnnualFuelIndex) : Option Nat := do
  guard (year ≥ 2020 && x.firstFinanceIndex > 0 && x.lastFinanceIndex ≥ x.firstFinanceIndex)
  guard (x.component == .basic || p == .motor || (p == .diesel && x.component == .roads))
  guard (x.applicableUnindexedChangeMills == 0 || applicableFuelBill (p == .diesel) year x)
  let adjusted := (x.priorIndexedMills : Int) + x.applicableUnindexedChangeMills
  guard (adjusted ≥ 0)
  return (adjusted.toNat * x.lastFinanceIndex + x.firstFinanceIndex/2) / x.firstFinanceIndex
structure RevenueNeutrality where
  estimatedLoss6357_7 : Nat
  lastCompletedFiscalYearReceiptsIncluding7361_1 : Nat
  lastCompletedFiscalYearLoss6357_7 : Nat
  deriving Repr, ToJson, FromJson
def neutralFuelRevenue (year : Nat) (q : RevenueNeutrality) : Option Int :=
  if year < 2011 || year ≥ 2019 then none else
  some ((q.estimatedLoss6357_7 : Int) +
    if year ≥ 2012 then (q.lastCompletedFiscalYearLoss6357_7 : Int) -
      q.lastCompletedFiscalYearReceiptsIncluding7361_1 else 0)
theorem index_and_neutrality_periods :
    let idx : AnnualFuelIndex := ⟨.basic,185,some ⟨2020,1,1⟩,5,100,105⟩
    reindexComponent .motor 2020 idx = some 200 ∧
    reindexComponent .aviation 2020 {idx with component := .roads} = none ∧
    neutralFuelRevenue 2011 ⟨1000,190,150⟩ = some 1000 ∧
    neutralFuelRevenue 2012 ⟨1000,190,150⟩ = some 960 ∧
    neutralFuelRevenue 2019 ⟨1000,190,150⟩ = none := by decide +kernel

structure MainFuelLevy where
  event : ExciseFuelEvent
  federalCut : Option FederalFuelCut := none
  -- For a cut outside the published schedule, add only the independently
  -- established increments above the recomputed statutory basic component.
  otherMillsUnderReduction : Option Nat := none
  componentIndex : Option AnnualFuelIndex := none
  motorNeutralityMicroDollars : Option RevenueNeutrality := none
  deriving Repr, ToJson, FromJson
def currentCutRate (q : MainFuelLevy) :=
  q.federalCut.bind (fuelBaseAfterCut (fuelProduct q.event.transaction == .diesel) (fuelDay q.event.transaction))
def continuedExemptVolume (q : MainFuelLevy) :=
  if (currentCutRate q).isSome then (q.federalCut.map (·.exemptAtCutMilliGallons)).getD 0 else 0
def totalFuelRate (q : MainFuelLevy) :=
  match currentCutRate q with
  | some r => q.otherMillsUnderReduction.map (r+·)
  | none => standardFuelRate (fuelProduct q.event.transaction) (fuelDay q.event.transaction)
def primaryFuelRows (src : String) (q : MainFuelLevy) : Plan FuelEffect :=
  let p := fuelProduct q.event.transaction
  let d := fuelDay q.event.transaction
  let diesel := src == "60050"
  let matching := diesel == (p == .diesel)
  let valid := matching && d.valid && q.federalCut.all (·.effective.valid)
  let year := fuelFiscalYear d
  let cut := currentCutRate q
  let volume := taxableFuelAfterExemptions q.event
  let exempt := continuedExemptVolume q
  let matched := valid && volume ≥ exempt
  let basic := [
    fuelTerm valid (if diesel then "Basic statutory rate of 16 cents per gallon."
                      else "Basic statutory rate of 18 cents per gallon.") ++
    fuelVolumeRow matched "Quantity and effective aggregate rate after exemptions." (volume-exempt) ++
    fuelTaxRow (matched && volume > exempt) (volume-exempt) (totalFuelRate q) ++
      [clause (matched && volume == exempt) False (.microDollars 0),
       clause (matching && !matched) False (.review "Verify the event and cut dates and the continuing exemption volume.")],
    [clause (valid && cut.isSome) False (.instruction "Recomputed statutory basic rate from the federal reduction date."),
     clause (valid && cut.isSome) False (.millsPerGallon (cut.getD 0))],
    fuelVolumeRow (matched && exempt > 0) "Continue the full or partial exemption in force at reduction." exempt]
  let swap := valid && p == .motor && year ≥ 2010
  let neutral := swap && year ≥ 2011 && year ≤ 2018
  let target := q.motorNeutralityMicroDollars.bind (neutralFuelRevenue year)
  let motorOnly := [
    fuelTerm swap "Additional statutory rate of 17.3 cents. Apply the annual adjustment when applicable.",
    fuelTerm neutral "Set the rate by this date for the coming fiscal year to replace section 6357.7 losses." ++
      [clause neutral False (.date ⟨year,3,1⟩),
       clause (neutral && target.isSome && target.getD 0 ≥ 0) False (.microDollars (target.getD 0).toNat),
       clause (neutral && target.getD 0 < 0) False (.review "Prior gain exceeds the estimated revenue loss.")],
    fuelTerm (neutral && year ≥ 2012) "Offset the gain or loss for the fiscal year ending before the rate determination, including applicable inventory receipts.",
    fuelTerm neutral "Avoid a net state revenue gain from the swap.",
    fuelTerm (swap && year ≥ 2019) "Restore the statutory swap rate from July 2019 and end the neutrality adjustments."]
  let roads := fuelTerm (valid && p != .aviation && d.stamp ≥ 20171101)
    (if diesel then "Additional statutory rate of 20 cents per gallon." else "Additional statutory rate of 12 cents per gallon.")
  let indexed := valid && year ≥ 2020
  let component := q.componentIndex.bind (reindexComponent p year)
  let window := fuelIndexWindow year
  let escalator := fuelTerm indexed "Each July index the associated rates, including previous increases. California CPI observation window and selected recomputed component follow." ++
    [clause indexed False (.date window.1),clause indexed False (.date window.2),
     clause (indexed && component.isSome) False (.millsPerGallon (component.getD 0)),
     clause (indexed && q.componentIndex.isSome && component.isNone) False
       (.review "Verify component, legislation, period and Department of Finance CPI series.")]
  let legislative := fuelTerm indexed (if diesel then
    "Legislated changes after July 1, 2017 enter the indexed base." else
    "Legislated increases after July 1, 2017 enter the indexed base.")
  ⟨src,basic ++ (if diesel then [] else motorOnly) ++ [roads,escalator,legislative]⟩
def mainFuelCase (diesel : Bool) : MainFuelLevy :=
  {event := ⟨.ordinary (taxedMoveExample diesel),[]⟩}
theorem federal_continuation_and_published_tax :
    let q := mainFuelCase false
    let reduced := {q with federalCut := some ⟨⟨2025,5,1⟩,180,80,true,20000⟩}
    totalFuelRate q = some 612 ∧ currentCutRate reduced = some 190 ∧
    totalFuelRate reduced = none ∧ totalFuelRate {reduced with otherMillsUnderReduction := some 432} = some 622 ∧
    taxableFuelAfterExemptions q.event - continuedExemptVolume reduced = 30000 := by decide +kernel
end TaxLaw.StateProcedureLaw
