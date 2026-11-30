import TaxLaw.AlternativeFuelMeasures
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
def ordinaryFuelSchedule (src : String) (x : RoadFuelAssessment) : Plan RegionalEffect :=
  let p := roadFuelPower x
  let general := !specialRoadRateOn x.day p || p == .lowGasAlcohol
  let tier := FuelSale.ordinaryAlternative x.day false false 0
  let reduced := general && ordinaryFederalOffset x && tier.isSome
  let normal := fun (c : Nat) =>
    regionalRow (general && tier == some c) "Statutory cents per gallon before a federal offset." ++
      regionalAmount (general && tier == some c) c
  let restored := fun (c : Nat) =>
    regionalRow (reduced && tier == some c) "Required combined state and federal cents per gallon." ++
      regionalAmount (reduced && tier == some c) (c+15)
  let rate := ordinaryRoadMills x
  ⟨src,[alternativeResult true x ++ regionalRow (!general) "Apply the special use-fuel rate for this product.",
    normal 14, normal 15, normal 16, normal 17, normal 18,
    regionalRow reduced "State cents per gallon after the corresponding federal fuel and allocation reductions." ++
      [clause (reduced && rate.isSome) False (regionalMoney ((rate.getD 0 : Nat)/(10 : Rat)))],
    restored 14, restored 15, restored 16, restored 17, restored 18,
    regionalRow (reduced && x.federalCut.any (fun c => c.exemptAtCutMilliGallons > 0))
      "Continue the exemption in force at the reduction. Apply section 9425 for IFTA returns."]⟩
theorem historical_use_schedule :
    let q := {ordinaryRoadCase with day := ⟨1990,8,1⟩, federalCut := some ⟨⟨1990,8,1⟩,150,120,true,0⟩}
    ordinaryRoadMills {q with day := ⟨1990,7,31⟩} = none ∧ ordinaryRoadMills q = some 170 ∧
    ordinaryRoadMills {q with day := ⟨1994,1,1⟩} = some 210 ∧
    roadFuelOwed {q with federalCut := some ⟨⟨1990,8,1⟩,150,120,true,500⟩} = some (17/2) := by decide +kernel

def specialUseMatches (src : String) (p : FuelSale.Power) : Bool :=
  match src with
  | "8651.4" => p == .dmeLpg | "8651.5" => p == .lpg | "8651.6" => p == .cng || p == .lng
  | "8651.9" => p == .dme | "8651.8" => p == .lowGasAlcohol | _ => false
def specialUseSchedule (src : String) (x : RoadFuelAssessment) : Plan RegionalEffect :=
  let p := roadFuelPower x
  let applies := specialUseMatches src p && specialRoadRateOn x.day p
  let modern := applies && x.day.stamp ≥ 20150101
  let rate := alternativeResult applies x
  let cite := regionalRow applies "Code references to the section 8651 rate for this fuel include this section."
  let exempt := regionalRow (applies && annualCoversUse x)
    "During the paid annual period, the flat tax replaces this and the ordinary use-fuel tax."
  let representation := regionalRow (applies && writtenAlternativeProtection x)
    "To the extent of written prepayment representations, the owner or operator is solely liable and the seller is relieved of collection and remittance."
  let six := regionalRow applies "Six cents per gallon." ++ rate
  ⟨src,if src == "8651.6" then [
    regionalRow (applies && !modern) "Seven cents per 100 standard cubic feet of CNG or six cents per LNG gallon." ++
      alternativeResult (applies && !modern) x,
    alternativeResult modern x,
    regionalRow (modern && p == .cng) "8.87 cents per 126.67 standard cubic feet or 5.66 pounds at standard pressure and temperature.",
    regionalRow (modern && p == .lng) "10.17 cents per 6.06 pounds.",cite,exempt,representation]
    else if src == "8651.8" then [regionalRow applies "One-half the section 8651 per-gallon rate." ++ rate,
      regionalRow x.ethanolOrMethanol "Code rate references to section 8651 for methanol or ethanol include this section."]
    else if src == "8651.5" then [six ++ cite ++ exempt]
    else [six,cite,exempt,representation]⟩
def specificFuelRateExample (src : String) : RoadFuelAssessment :=
  match src with
  | "8651.4" => {ordinaryRoadCase with product := .dmeLpg}
  | "8651.5" => {ordinaryRoadCase with product := .lpg}
  | "8651.6" => alternateGasCase
  | "8651.8" => { ordinaryRoadCase with
      ethanolOrMethanol := true
      proportionGasolineOrDieselPPM := 150000
      identity := {alternativeIdentity with alcohol := true, producedForPropulsionByFederalStandards := true} }
  | _ => {ordinaryRoadCase with product := .dme}
theorem dimethyl_new_rate :
    let q := specificFuelRateExample "8651.4"
    roadFuelOwed {q with day := ⟨2021,6,30⟩} = some 18 ∧
    roadFuelOwed {q with day := ⟨2021,7,1⟩} = some 6 := by decide +kernel
end TaxLaw.StateProcedureLaw
