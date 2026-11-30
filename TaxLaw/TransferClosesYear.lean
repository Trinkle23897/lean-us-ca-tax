import TaxLaw.TestsForAssetTransfers
import TaxLaw.CompanyRateOrder
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open Reorg (Kind Succession succeeds formOnly shareholderRoute)
deriving instance Repr,ToJson,FromJson for Succession

def coveredAssets : Succession → Prop
  | .corporateLiquidation332 => True
  | .transfer361 k all paid =>
    k=.mergerA ∨ k=.assetsC ∨ k=.changeF ∨ ((k=.controlledD ∨ k=.courtG) ∧ all ∧ paid)

theorem qualifying_transfers (s : Succession) : succeeds s ↔ coveredAssets s := by
   cases s with
   | corporateLiquidation332 => simp [succeeds,coveredAssets]
   | transfer361 k a b => cases k <;> simp [succeeds,shareholderRoute,coveredAssets]

structure TransferYear where
   facts : Succession
   otherwiseCloses : Date
   completionDay : Date
   electedSubstantiallyAllDay : Option Date
   acceptedByRegulationAndOnlyLiquidatingThereafter : Bool
   kind : Franchise.Industry
   properFederal38and53Items : List Nat
   properPart11CreditItems : List Nat
   deriving Repr,ToJson,FromJson

def properDates (x : TransferYear) :=
   x.otherwiseCloses.valid && x.completionDay.valid &&
   (x.electedSubstantiallyAllDay.all fun d => d.valid && d.stamp≤x.completionDay.stamp)

def dateOfTransfer (x : TransferYear) :=
   if x.acceptedByRegulationAndOnlyLiquidatingThereafter then
      x.electedSubstantiallyAllDay.getD x.completionDay else x.completionDay

def shortYearLaw (x : TransferYear) : Option String :=
   if (dateOfTransfer x).stamp<x.otherwiseCloses.stamp then
     some (if x.kind==.operating then "CA:23151.1" else "CA:23181")
   else none

structure SuccessionDate where
   forcedClose : Option Date
   stateShortYearRule : Option String
   barsLaterLossCarrybackToTransferor : Bool
   federalCredits : List Nat
   stateCredits : List Nat
   deriving Repr,DecidableEq,ToJson

def closeAtTransfer (x : TransferYear) : Option (Option SuccessionDate) :=
   if !properDates x then none
   else if !succeeds x.facts then some none
   else if formOnly x.facts then some (some
     ⟨none,none,false,x.properFederal38and53Items,x.properPart11CreditItems⟩)
   else if (dateOfTransfer x).stamp>x.otherwiseCloses.stamp then none
   else some (some ⟨some (dateOfTransfer x),shortYearLaw x,true,
         x.properFederal38and53Items,x.properPart11CreditItems⟩)

theorem termination_and_credits (x : TransferYear) (v : Option SuccessionDate) :
    closeAtTransfer x=some v ↔ properDates x ∧
      ((¬coveredAssets x.facts ∧ v=none) ∨
       (coveredAssets x.facts ∧ ∃ w,v=some w ∧
         w.federalCredits=x.properFederal38and53Items ∧ w.stateCredits=x.properPart11CreditItems ∧
         ((formOnly x.facts ∧ w.forcedClose=none ∧ w.stateShortYearRule=none ∧
           ¬w.barsLaterLossCarrybackToTransferor) ∨
          (¬formOnly x.facts ∧ (dateOfTransfer x).stamp≤x.otherwiseCloses.stamp ∧
           w.forcedClose=some (dateOfTransfer x) ∧ w.stateShortYearRule=shortYearLaw x ∧
           w.barsLaterLossCarrybackToTransferor)))) := by
     cases v with
     | none => simp [closeAtTransfer,←qualifying_transfers];grind
     | some w => cases w; simp [closeAtTransfer,←qualifying_transfers];grind

theorem earlier_day_needs_cessation (x : TransferYear) (d : Date) :
   dateOfTransfer x=d ↔
    (x.acceptedByRegulationAndOnlyLiquidatingThereafter ∧ x.electedSubstantiallyAllDay=some d) ∨
    ((¬x.acceptedByRegulationAndOnlyLiquidatingThereafter ∨ x.electedSubstantiallyAllDay=none) ∧
          x.completionDay=d) := by
    cases h : x.electedSubstantiallyAllDay <;> simp [dateOfTransfer,h] <;> grind

def takeAssets (k : Kind) (distributed : Bool) : TransferYear :=
   ⟨.transfer361 k true distributed,⟨2025,12,31⟩,⟨2025,12,31⟩,some ⟨2025,9,29⟩,
         true,.operating,[300,190],[220,50,160]⟩
end TaxLaw.CompanyGroupLaw
