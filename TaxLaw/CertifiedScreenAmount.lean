import TaxLaw.CaliforniaScreenProduction
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Program Production filmBase projectCap productionTest creditPreview)

/-- The certificate issued is a ceiling. Expenditures are eligible
    charges after industry exclusions, with uplifts kept disjoint. -/
structure ScreenGrant where
  charges : Production
  category : FilmCategory
  schedule : ScreenSchedule
  allVisualCosts : Nat
  deriving Repr,ToJson,FromJson

def screenChecks (p : Program) (x : ScreenGrant) :=
   let c := x.charges
   productionTest p c && typeQualified p x.category && (filmingSchedule p x.schedule).2 &&
   c.typeOfWork==x.category.kind && c.daysHereBP==x.schedule.daysHereBP &&
   c.budgetHereBP==x.schedule.costsHereBP && c.qualified≤x.schedule.budgetWithQualifiedExpenditures &&
   ((pictureLimit p c.typeOfWork).isSome || c.qualified≤projectCap p c.typeOfWork) &&
   c.qualifiedVisual≤x.allVisualCosts &&
   (c.qualifiedVisual==0 || c.qualifiedVisual≥10000000 || 4*c.qualifiedVisual≥3*x.allVisualCosts)

def diversityPercent (p : Program) (x : Production) :=
   if p≠.fourth ∨ x.diversityAwardByCFC ∨ (x.typeOfWork=.independent ∧ x.qualified≤10000000)
   then 100 else 96

def cumulativePercentage (p : Program) (x : Production) :=
   let base := min x.qualified (projectCap p x.typeOfWork)
   let ordinary := x.typeOfWork==.feature || x.typeOfWork==.laterRelocation
   let locations := x.remoteOriginal+x.qualifiedVisual +
       if p=.second then x.localResidentRemoteWages+x.musicInState else 0
   let premium := if p≠.first ∧ ordinary then 5*min locations base else 0
   let extra := if p=.third ∨ p=.fourth then
     (if x.typeOfWork=.firstRelocation then 5 else 10)*x.localResidentRemoteWages else 0
   base*filmBase p x.typeOfWork+premium+extra

def screenGrant (p : Program) (x : ScreenGrant) : Option Nat :=
  if screenChecks p x then some (min x.charges.certified (creditPreview p x.charges)) else none

theorem diversity_and_uplifts (p : Program) (x : Production) :
   creditPreview p x=DRD.ratio (diversityPercent p x) 10000 (cumulativePercentage p x) := by
  unfold creditPreview cumulativePercentage diversityPercent
  cases p <;> cases x.typeOfWork <;> simp <;> grind

theorem certified_screen_limit (p : Program) (x : ScreenGrant) (v : Nat) :
   screenGrant p x=some v ↔ screenChecks p x ∧
   let preview := (diversityPercent p x.charges*cumulativePercentage p x.charges+5000)/10000
   v≤x.charges.certified ∧ v≤preview ∧ (v=x.charges.certified ∨ v=preview) := by
  simp [screenGrant,diversity_and_uplifts,DRD.ratio];omega

def independentAward (cost : Nat) : ScreenGrant :=
   let category := {producer 2500 with budgetPerFeatureOrEpisode:=cost}
   let schedule := {locationExample 180 with budgetWithQualifiedExpenditures:=cost}
   ⟨⟨.independent,cost,0,0,0,0,7200,7500,false,3500000,true⟩,category,schedule,0⟩

theorem small_independent_exception :
    screenGrant .fourth (independentAward 10000000)=some 3500000 ∧
    screenGrant .fourth (independentAward 10000001)=some 3360000 := by decide +kernel
end TaxLaw.StateCreditLaw
