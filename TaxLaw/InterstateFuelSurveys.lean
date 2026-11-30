import TaxLaw.InterstateFuelAuthority
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
structure DieselSurveyWindow where
  first : Date
  last : Date
  due : Date
  validThrough : Date
  eia : Bool
  deriving Repr, DecidableEq
def weeklySurveyWindow (effective : Date) : Option DieselSurveyWindow :=
  let y := effective.year
  if !effective.valid || effective.day != 1 then none
  else if effective.month == 1 && y ≥ 1998 && y ≤ 2013 then
    some ⟨⟨y-2,9,1⟩,⟨y-1,8,31⟩,⟨y-1,10,1⟩,if y == 2013 then ⟨y,6,30⟩ else ⟨y,12,31⟩,false⟩
  else if effective.month == 7 && y ≥ 2013 then
    some ⟨⟨y-1,2,1⟩,⟨y,1,31⟩,⟨y,3,1⟩,⟨y+1,6,30⟩,true⟩
  else none
inductive WeeklySource where
  | fuelPriceAndSupplyUpdate | eia | approvedAlternate (delayedOrDiscontinued : Bool)
  deriving Repr, ToJson, FromJson
def permissibleWeeklySource (eia : Bool) : WeeklySource → Bool
  | .eia => eia | .fuelPriceAndSupplyUpdate => !eia | .approvedAlternate delayed => delayed
structure WeeklyDieselSurvey where
  effective : Date
  established : Date
  reportFirst : Date
  reportLast : Date
  source : WeeklySource
  completeWeeklySeriesForReportedPeriod : Bool
  -- California retail prices including federal excise but excluding state
  -- excise and sales/use taxes. Preserve the mean until the final rounding.
  adjustedWeeklyPricesMills : List Nat
  specifiedCombinedSalesTaxPPM : Nat
  deriving Repr, ToJson, FromJson
def impliedDieselComponent (x : WeeklyDieselSurvey) : Option Nat := do
  let w ← weeklySurveyWindow x.effective
  guard (x.reportFirst == w.first && x.reportLast == w.last && permissibleWeeklySource w.eia x.source)
  guard (x.completeWeeklySeriesForReportedPeriod && !x.adjustedWeeklyPricesMills.isEmpty)
  let divisor := x.adjustedWeeklyPricesMills.length*1000000
  return (x.adjustedWeeklyPricesMills.sum*x.specifiedCombinedSalesTaxPPM + divisor/2) / divisor
def dieselSurveyRows (src : String) (x : WeeklyDieselSurvey) : Plan FuelEffect :=
  let window := weeklySurveyWindow x.effective
  let rate := impliedDieselComponent x
  let official := (fuelRateOn .diesel x.effective).map (·.interstateAddition)
  let w := window.getD ⟨x.effective,x.effective,x.effective,x.effective,false⟩
  let rowFor := fun (eia : Bool) =>
    let active := window.isSome && w.eia == eia
    fuelTerm active (if eia then "Use EIA weekly prices or an authorized substitute upon delay or discontinuance."
                             else "Use Fuel Price And Supply Update or substitute upon delay or discontinuance.") ++
    fuelTerm active "Price period start, end, determination deadline and scheduled end of rate." ++
    [clause active False (.date w.first),clause active False (.date w.last),clause active False (.date w.due),
     clause active False (.date w.validThrough),
     clause (active && (!x.established.valid || x.established.stamp > w.due.stamp || x.established.stamp < w.last.stamp)) False
       (.review "Confirm the board determination date and the complete survey."),
     clause (active && rate.isSome) False (.millsPerGallon (rate.getD 0)),
     clause (active && rate.isNone) False (.review "Confirm source and full weekly retail series including federal excise and excluding state excise and sales or use taxes."),
     clause (active && rate.isSome && official.isSome && rate != official) False
       (.review "Reconcile these inputs with the published interstate rate and special sales tax adjustments.")]
  ⟨src,[rowFor false ++ [clause window.isNone False (.review "Check the rate establishment cycle.")],
    [clause (x.effective.stamp == 20130101 && x.effective.valid) False (.date ⟨2013,6,30⟩)],rowFor true]⟩
def fuelSurveyCase : WeeklyDieselSurvey :=
  ⟨⟨2025,7,1⟩,⟨2025,2,14⟩,⟨2024,2,1⟩,⟨2025,1,31⟩,.eia,true,List.replicate 52 3885,130000⟩
theorem diesel_survey_switch :
    (weeklySurveyWindow ⟨2013,1,1⟩).map (·.validThrough) = some ⟨2013,6,30⟩ ∧
    (weeklySurveyWindow ⟨2013,7,1⟩).map (·.eia) = some true ∧
    impliedDieselComponent fuelSurveyCase = some 505 ∧
    impliedDieselComponent {fuelSurveyCase with source := .approvedAlternate false} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
