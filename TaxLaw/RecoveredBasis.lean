import TaxLaw.TransferRights
namespace TaxLaw.Markets
open SourceReading Lean

-- After §1245(a)(3) classification and testing that basis reflects
-- these periods. Less than allowable requires adequate evidence.
structure Deducted where
  allowable : Nat
  allowed : Nat
  substantiated : Bool
  from194BasisBeforeTenthPriorYear : Bool
  deriving Repr, ToJson, FromJson
def addBack (d : Deducted) :=
  if d.from194BasisBeforeTenthPriorYear then 0 else
  if d.substantiated then d.allowed else max d.allowed d.allowable
def recompute (v : List Deducted) (basis : Nat) := basis + (v.map addBack).sum
def machineProfit (v : List Deducted) (basis valuation : Nat) :=
  min valuation (recompute v basis) - basis
theorem only_recovery (v : List Deducted) (basis value : Nat) :
    machineProfit v basis value = min (value-basis) (v.map addBack).sum := by
  unfold machineProfit recompute; omega

inductive Conveyance where
  | full | gift | death (income691 : Bool)
  | carry332_351_361_721_731 (otherwiseRecognized : Nat)
      (exemptNoncoop immediate511UnrelatedUse : Bool)
  | replaced1031_1033 (otherwiseRecognized newNon1245NotCounted : Nat)
def ordinary1245 (tentative : Nat) : Conveyance → Nat
  | .full | .death true | .carry332_351_361_721_731 _ true false => tentative
  | .gift | .death false => 0
  | .carry332_351_361_721_731 g _ _ => min tentative g
  | .replaced1031_1033 g f => min tentative (g+f)
structure Depreciable where
  section1245 : Bool
  periods : List Deducted
  adjustedBasis : Nat
  realizedOrOtherDispositionFMV : Nat
  transfer : Conveyance
def tentative1245 (p : Depreciable) :=
  machineProfit p.periods p.adjustedBasis p.realizedOrOtherDispositionFMV
def exceptional1245 (p : Depreciable) := match p.transfer with
  | .full => false | _ => true
def after1245 (p : Depreciable) := ordinary1245 (tentative1245 p) p.transfer
def personalRecapture : Article "US:1245" :=
  ⟨checked Depreciable.section1245 exceptional1245 tentative1245 after1245 after1245 (by
    intro x _; cases h : x.transfer <;> simp [exceptional1245,after1245,h,ordinary1245])⟩
theorem death_and_replacement (g r other : Nat) :
    ordinary1245 g (.death false) = 0 ∧
    ordinary1245 g (.replaced1031_1033 r other) ≤ r+other :=
  ⟨rfl,Nat.min_le_right ..⟩

-- Full sales with all depreciation after 1975. The category includes
-- the §1250(a)(1)(B) qualifying 85% building and optional portions.
inductive BuildingKind where
  | ordinary | regulatedHousing (fullMonthsHeld : Nat)
  | rehabilitation167k (fullMonthsAfterService : Nat)
  deriving Repr, ToJson, FromJson
def buildingRate : BuildingKind → Nat
  | .ordinary => 100
  | .regulatedHousing m | .rehabilitation167k m => 100-(m-100)
def percentDollars (n rate : Nat) := (n*rate+50)/100
structure Building where
  adjustments : Nat
  straightLine : Nat
  otherRehabilitationAdditional : Nat
  classification : BuildingKind
  deriving Repr, ToJson, FromJson
def additional (moreThanYear : Bool) (b : Building) :=
  (if moreThanYear then b.adjustments-b.straightLine else b.adjustments)+b.otherRehabilitationAdditional
def ordinary1250 (gain : Nat) (moreThanYear : Bool) (b : Building) :=
  percentDollars (min gain (additional moreThanYear b)) (buildingRate b.classification)
def realRecapture : Article "US:1250" :=
  ⟨direct (fun x : Bool × Nat × Bool × Building => x.1)
      (fun x => ordinary1250 x.2.1 x.2.2.1 x.2.2.2)⟩
theorem straight_line (gain d : Nat) (c : BuildingKind) :
    ordinary1250 gain true ⟨d,d,0,c⟩ = 0 := by
  simp [ordinary1250,percentDollars,additional]
end TaxLaw.Markets
