import TaxLaw.ClassEvidence
import TaxLaw.BonusAndRegularRecovery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

inductive BonusSubject where
  | tangible | software167 | qualifiedFilm181 | liveTheater181 | recording181
  deriving Repr, BEq, ToJson, FromJson

structure FirstYear168 where
  subject : BonusSubject := .tangible
  acquiredForTax : Date
  firstReleaseOrLivePerformance : Bool := false
  recordingProductionBeganInEligibleYear : Bool := false
  purchase179 : Bool := true
  previouslyUsedByBuyer : Bool := false
  firstLessorUse : Bool := false
  spanOfUnitsMonths : Nat := 0
  soldByDeadlineAfterLastUnit : Bool := false
  sameUserAfterLastSale : Bool := false
  usedInRegulatedBusiness163j : Bool := false
  floorPlanInterestAdded163j : Bool := false
  subject263A : Bool := false
  transportation : Bool := false
  aircraft : Bool := false
  agriculturalOrFirefighting : Bool := false
  productionMonths : Nat := 0
  estimatedCost : Nat := 0
  purchaseCost : Nat := 0
  nonrefundableDepositAtSigning : Nat := 0
  onlyProductionCostBefore2027 : Option Nat := none
  plantElection : Bool := false
  previousElectionAtPlanting : Bool := false
  plantedDomesticallyByFarmer : Bool := false
  fruitMultiCrop : Bool := false
  monthsToMarketableYield : Nat := 0
  election : Machine.Choice := .ordinary
  deriving Repr, ToJson, FromJson

namespace FirstYear168
def deemedFirst (b : FirstYear168) :=
  b.firstLessorUse && b.spanOfUnitsMonths≤12 && b.soldByDeadlineAfterLastUnit && b.sameUserAfterLastSale

def acquisition (b : FirstYear168) (x : RecoveryAsset) :=
  x.original || b.deemedFirst || (b.purchase179 && !b.previouslyUsedByBuyer)

def aviation (b : FirstYear168) :=
  b.aircraft && (!b.transportation || b.agriculturalOrFirefighting) && b.purchase179 &&
  10*b.nonrefundableDepositAtSigning≥min b.purchaseCost 1000000 &&
  b.productionMonths>4 && b.purchaseCost>200000

def ordinaryClass (b : FirstYear168) (r : RecoveryElection) :=
  match b.subject with
  | .tangible => r.applies && (r.asset.gds≤240 || r.asset.gds==300)
  | .software167 => true
  | .qualifiedFilm181 | .liveTheater181 => b.firstReleaseOrLivePerformance
  | .recording181 => b.firstReleaseOrLivePerformance && b.recordingProductionBeganInEligibleYear

def longer (b : FirstYear168) (r : RecoveryElection) :=
  b.ordinaryClass r && !b.aviation && (r.asset.gds≥120 || b.transportation) &&
    b.subject263A && b.productionMonths>12 && b.estimatedCost>1000000

def plant (b : FirstYear168) (r : RecoveryElection) :=
  b.plantedDomesticallyByFarmer && (r.asset.kind== .treeOrVine ||
    (b.fruitMultiCrop && b.monthsToMarketableYield>24))

def eligible (b : FirstYear168) (r : RecoveryElection) (f : Bool) :=
  !b.previousElectionAtPlanting && !r.required f &&
  !b.usedInRegulatedBusiness163j && !b.floorPlanInterestAdded163j &&
    b.acquisition r.asset && (b.ordinaryClass r || b.aviation)

-- Calendar tax years, September 28, 2017 acquisition vintage and later.
-- For the planting election both dates are the planting or grafting date.
def specialRate (b : FirstYear168) (r : RecoveryElection) (f : Bool) : Nat :=
  let d := r.asset.placed
  let plant := b.plantElection && b.plant r
  let a := if plant then d else b.acquiredForTax
  let special := !plant && (b.longer r || b.aviation)
  if !a.valid || !d.valid || a.stamp≤20170927 || a.stamp>d.stamp ||
      !(plant || b.eligible r f) || (b.election== .electOut && !plant) then 0
  else if a.stamp>20250119 then
    if d.year==2025 && b.election== .transition then (if special then 60 else 40) else 100
  else
    min 100 (20*((if special then 2028 else 2027)-d.year))

def allowance (b : FirstYear168) (r : RecoveryElection) (f : Bool) (cost : Nat) :=
  let qualifying := if b.acquiredForTax.stamp≤20250119 && b.longer r then
                       min cost (b.onlyProductionCostBefore2027.getD cost) else cost
  min cost ((qualifying*b.specialRate r f+50)/100)

def clausesK (b : FirstYear168) (r : RecoveryElection) (f : Bool) (cost : Nat) : List EstimateLine :=
  let x := r.asset
  let q := b.eligible r f
  let rate := b.specialRate r f
  let plant := b.plantElection && b.plant r
  let expense := b.allowance r f cost
  let ok := rate>0 && !plant
  let subject := fun k => b.subject==k && b.ordinaryClass r
  let acq := b.acquisition x
  let aircraft := q && b.aviation
  let car := x.kind== .auto
  let early := car && q && b.acquiredForTax.stamp≤20170927 && x.placed.stamp>20170927
  let amounts := baseLine ok expense
  let transition := b.election== .transition && x.placed.year==2025
  let vintage := b.acquiredForTax.stamp>20250119
  let t := metTest
  let removed := taxLine true "No operative text at this position in the frozen version."
  [t ok,amounts,baseLine ok (cost-expense),t q,t q,
   t (r.applies && x.gds≤240),t (subject .software167),t (x.gds==300),t (subject .qualifiedFilm181),
   t (subject .liveTheater181),t (subject .recording181),t acq,
   t (q && b.longer r),t (b.ordinaryClass r && acq),t (x.gds≥120 || b.transportation),t b.subject263A,
   t (b.productionMonths>12 && b.estimatedCost>1000000),t b.transportation,t b.aviation,
   t aircraft,t acq,t (b.aircraft && (!b.transportation || b.agriculturalOrFirefighting)),
   fractionLine (b.aircraft && b.purchase179) (min b.purchaseCost 1000000) 10,
   fractionLine b.aircraft b.purchaseCost 10,baseLine b.aircraft 100000,
   t (b.aircraft && b.productionMonths>4 && b.purchaseCost>200000),
   numbers (b.productionMonths>4) b.productionMonths,baseLine (b.purchaseCost>200000) b.purchaseCost,
   t (r.required f),t (r.electADS && !r.required f),t r.required280F,
   t (!b.previouslyUsedByBuyer && b.purchase179),t (!b.previouslyUsedByBuyer),t b.purchase179,
   t b.deemedFirst,t b.firstLessorUse,t (b.soldByDeadlineAfterLastUnit && b.spanOfUnitsMonths≤12),
   t b.sameUserAfterLastSale,quarterDate b.deemedFirst b.acquiredForTax,
   t (car && ok),baseLine (car && ok) 8000,taxLine ok "Include for §280F(b)(2) recapture.",
   t early,baseLine (early && x.placed.year==2018) 6400,baseLine (early && x.placed.year==2019) 4800,
   amounts,t b.firstReleaseOrLivePerformance,quarterDate (subject .qualifiedFilm181) x.placed,
   quarterDate (subject .liveTheater181) x.placed,quarterDate (subject .recording181) x.placed,
   removed,removed,t plant,baseLine plant expense,baseLine plant (cost-expense),t (b.plant r),
   t (x.kind== .treeOrVine),t (b.fruitMultiCrop && b.monthsToMarketableYield>24),t (!b.plantedDomesticallyByFarmer),
   taxLine plant "Revocation needs consent.",taxLine b.previousElectionAtPlanting "Exclude at service.",
   baseLine plant expense,removed,taxLine (b.election== .electOut) "Class election, revocation requires consent.",
   removed,t (b.usedInRegulatedBusiness163j || b.floorPlanInterestAdded163j),t b.usedInRegulatedBusiness163j,
   t b.floorPlanInterestAdded163j,t (ok && transition && vintage),
   rateAtRow (ok && transition && vintage && rate==40) 40 100,
   rateAtRow (ok && transition && vintage && rate==60) 60 100,
   rateAtRow (plant && transition && x.placed.stamp>20250119) 40 100,
   taxLine transition "Observe election time and manner."]
end FirstYear168

def machineService (y : Nat) : RecoveryElection :=
  {asset:={kind:= .ordinary,placed:=⟨y,4,1⟩}}

def januaryContract (d : Nat) : FirstYear168 := {acquiredForTax:=⟨2025,1,d⟩}

theorem two_vintages_in_next_year :
    (januaryContract 19).specialRate (machineService 2025) false=40 ∧
    (januaryContract 19).specialRate (machineService 2026) false=20 ∧
    (januaryContract 20).specialRate (machineService 2026) false=100 ∧
    (januaryContract 20).specialRate (machineService 2026) true=0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
