import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CleanTechnology where
  | wind | offshoreWind | solar | storage | fuelCell | advancedNuclear | other
  deriving Repr, DecidableEq, ToJson, FromJson

def windEnergy (t : CleanTechnology) := t == .wind || t == .offshoreWind
def earlyTermination (t : CleanTechnology) (began placed : Date) :=
  (windEnergy t || t == .solar) && began.stamp > 20260704 && placed.stamp > 20271231
def fixedPhasePct (began : Date) :=
  if began.year ≤ 2033 then 100 else if began.year == 2034 then 75 else if began.year == 2035 then 50 else 0

structure EnergyLocation where
  brownfield : Bool
  statisticalArea : Bool
  metropolitan : Bool
  fossilJobsSince2010Bps : Nat
  fossilLocalTaxSince2010Bps : Nat
  unemploymentAtLeastPreviousNational : Bool
  coalMineClosureYear : Nat
  coalGeneratorRetirementYear : Nat
  adjoinsQualifyingCoalTract : Bool
  nuclearJobsSince2010Bps : Nat
  deriving Repr, ToJson, FromJson

def decliningFossilArea (s : EnergyLocation) :=
  s.statisticalArea && s.unemploymentAtLeastPreviousNational &&
    (s.fossilJobsSince2010Bps ≥ 17 || s.fossilLocalTaxSince2010Bps ≥ 2500)
def retiredCoalArea (s : EnergyLocation) :=
  s.coalMineClosureYear ≥ 2000 || s.coalGeneratorRetirementYear ≥ 2010
def nuclearJobs (s : EnergyLocation) (tech : CleanTechnology) (yearStart : Date) :=
  tech == .advancedNuclear && yearStart.stamp > 20250704 && s.metropolitan && s.nuclearJobsSince2010Bps ≥ 17
def energyArea (s : EnergyLocation) (tech : CleanTechnology) (yearStart : Date) :=
  s.brownfield || decliningFossilArea s || retiredCoalArea s || s.adjoinsQualifyingCoalTract ||
    nuclearJobs s tech yearStart

structure DomesticProducts where
  certification : Bool
  usSteelAndIron : Bool
  domesticManufacturedCost : Nat
  totalManufacturedCost : Nat
  directPay6417 : Bool
  exceptionGranted : Bool
  increaseInOverallCostBps : Nat
  insufficientQuantityOrQuality : Bool
  transitionRelief : Bool
  deriving Repr, ToJson, FromJson

def domesticThreshold (e : Production.Elect) (began : Date) (offshore : Bool) :=
  let first := if e == .cleanInvestment then 20250616 else 20250101
  if e == .oldInvestment || e == .oldOutput || began.stamp < first then
    if offshore then 2000 else 4000
  else if began.year == 2025 then (if offshore then 2750 else 4500)
  else if began.year == 2026 then (if offshore then 3500 else 5000)
  else if e == .cleanOutput && offshore && began.year == 2027 then 4500 else 5500
def domesticShareMet (d : DomesticProducts) (bps : Nat) :=
  d.domesticManufacturedCost ≤ d.totalManufacturedCost &&
    10000*d.domesticManufacturedCost ≥ bps*d.totalManufacturedCost
def domesticMet (d : DomesticProducts) (bps : Nat) :=
  d.certification && d.usSteelAndIron && domesticShareMet d bps
def directPayRelief (d : DomesticProducts) :=
  d.exceptionGranted && (d.increaseInOverallCostBps > 2500 || d.insufficientQuantityOrQuality || d.transitionRelief)
def directPayPct (d : DomesticProducts) (passes : Bool) (watts : Nat) (began : Date) :=
  if !d.directPay6417 || passes || watts < 1000000 || directPayRelief d || began.year < 2024 then 100
  else if began.year == 2024 then 90 else if began.year == 2025 then 85 else 0

theorem domestic_thresholds_diverge :
    domesticThreshold .cleanOutput ⟨2025,6,15⟩ false = 4500 ∧
    domesticThreshold .cleanInvestment ⟨2025,6,15⟩ false = 4000 ∧
    domesticThreshold .cleanInvestment ⟨2025,6,16⟩ false = 4500 ∧
    domesticThreshold .cleanInvestment ⟨2027,1,1⟩ true = 5500 ∧
    domesticThreshold .cleanOutput ⟨2027,1,1⟩ true = 4500 := by decide +kernel

theorem separate_wind_start_and_service :
    earlyTermination .wind ⟨2026,7,4⟩ ⟨2028,1,1⟩ = false ∧
    earlyTermination .wind ⟨2026,7,5⟩ ⟨2027,12,31⟩ = false ∧
    earlyTermination .solar ⟨2026,7,5⟩ ⟨2028,1,1⟩ = true ∧
    earlyTermination .storage ⟨2026,7,5⟩ ⟨2028,1,1⟩ = false := by decide +kernel

structure AgriculturalCooperative where
  eligible1381 : Bool
  farmOwnershipDirectOrQualifiedEntitiesBps : Nat
  timelyPatronageElection : Bool
  amountAssigned : Nat
  periodEnd : Date
  patronNotified : Option Date
  priorReduction : Nat
  priorRetained : Nat
  deriving Repr, ToJson, FromJson

def farmCoop (x : AgriculturalCooperative) :=
  x.eligible1381 && x.farmOwnershipDirectOrQualifiedEntitiesBps > 5000 &&
    x.farmOwnershipDirectOrQualifiedEntitiesBps ≤ 10000
def assignmentDate (x : AgriculturalCooperative) :=
  let notified := x.patronNotified.getD x.periodEnd
  if notified.stamp < x.periodEnd.stamp then notified else x.periodEnd
def cooperativeUse (x : AgriculturalCooperative) (n : Nat) : CreditRows :=
  let member := farmCoop x
  let elected := member && x.timelyPatronageElection
  let assigned := if elected then x.amountAssigned else 0
  let ok := member && assigned ≤ n && (!elected ||
    (x.periodEnd.valid && (x.patronNotified.getD x.periodEnd).valid))
  let reduced := member && x.priorReduction > 0
  let increase := x.priorReduction-x.priorRetained
  [[money ok assigned,requireReview (member && !ok) "Confirm assignment amount and patron dates."],
   [note elected "Apportion by patronage. Timely election irrevocable for the year."],
   [money (ok && elected) assigned],
   [money ok (n-assigned)],
   [clause (ok && elected) False (.date (assignmentDate x)),note (ok && elected) "Use first patron year ending on or after this date."],
   [money reduced increase],
   [money reduced x.priorReduction],
   [money reduced x.priorRetained],
   [money reduced increase,note reduced "Increase cooperative tax, excluding increase from credit computations."],
   [note member "Section 1381(a) organization with majority agricultural ownership."]]

end TaxLaw.BusinessCreditsLaw
