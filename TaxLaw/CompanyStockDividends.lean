import TaxLaw.PreferredDisposition

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- A homogeneous tranche excluded under §305(a). Feed the tests
-- directly to the existing per-lot basis allocation. Values are cents.
structure DistributedRights where
  shares : StockPayout
  distributedOn : Date
  filedOn : Option Date
  dueIncludingExtension : Date
  receiptYearElectionInRequiredManner : Bool
  expired : Bool
  exerciseCents : Option Nat
  oldValueCents : Nat
  newValueCents : Nat
  oldBasisCents : Nat
  allOfLotAndValuationsEstablished : Bool
  deriving Repr, FromJson, ToJson
def rightsElection (s : DistributedRights) :=
  s.receiptYearElectionInRequiredManner &&
    s.filedOn.any (fun d => s.distributedOn.stamp ≤ d.stamp && d.stamp ≤ s.dueIncludingExtension.stamp)
def asDivision (s : DistributedRights) : Payout.Division :=
  let event := if s.shares.event != .right then Payout.Transaction.stock
    else if s.expired then .expiredRights
    else .soldOrExercisedRights (rightsElection s) s.exerciseCents
  ⟨tests305 s.shares,s.oldValueCents,s.newValueCents,s.oldBasisCents,event,s.allOfLotAndValuationsEstablished⟩
def rightsSplit (s : DistributedRights) :=
  if valid305 s.shares && excluded305 s.shares && literalStock s.shares &&
    s.distributedOn.valid && s.distributedOn.stamp ≥ 19540622 && s.filedOn.all (·.valid) &&
    s.dueIncludingExtension.valid && !(s.expired && s.exerciseCents.isSome) then
      (Payout.allocate (asDivision s)).toOption else none
def rightsSample (n : Nat) : DistributedRights :=
  ⟨{simpleShare with event := .right},⟨2025,1,1⟩,none,⟨2026,10,15⟩,true,false,
     some 2000,10000,n,11500,true⟩
theorem allocation_conservation (x : DistributedRights) :
    x.oldBasisCents-Payout.shifted (asDivision x)+Payout.shifted (asDivision x) = x.oldBasisCents :=
  Payout.exact_cost (asDivision x)
theorem rights_at_fifteen :
    let allocated := fun s => (rightsSplit s).map Payout.Respective.allocatedNewCents
    allocated (rightsSample 1499) = some 0 ∧ allocated (rightsSample 1500) = some 1500 ∧
    allocated {rightsSample 1499 with filedOn := some ⟨2026,10,15⟩} = some 1499 ∧
    allocated {rightsSample 1499 with filedOn := some ⟨2026,10,16⟩} = some 0 :=
  by decide +kernel
def basisRows (s : DistributedRights) : List Finding :=
  let r := rightsSplit s
  let ok := r.isSome
  let x := r.getD ⟨0,0,0,none⟩
  let right := ok && s.shares.event == .right
  let small := right && 20*s.newValueCents < 3*s.oldValueCents
  [[clause ok False (.cents x.remainingOldCents),clause ok False (.cents x.allocatedNewCents),
    clause (ok ∧ x.exercisedBasisCents.isSome) False (.cents (x.exercisedBasisCents.getD 0)),
    clause (¬ok ∧ excluded305 s.shares ∧ s.distributedOn.stamp ≥ 19540622)
      False (.review "Verify receipt date, homogeneous rights, election and FMVs at distribution.")],
   instructionIf small "Test the zero-basis exception.",
   instructionIf right "Nonincludible distribution of rights on existing stock.",
   [clause small False (.cents s.newValueCents)],
   [clause small (rightsElection s) (.cents 0)],
   instructionIf (right && rightsElection s) "Timely election for the year of receipt is irrevocable.",
   instructionIf (s.distributedOn.valid && s.distributedOn.stamp < 19540622) "Refer to §1052."]

-- Recompute §306(a) with state basis and E&P. The California share is
-- determined independently under allocation or apportionment rules.
structure StatePreferredSource where
  stateFacts : PreferredSale
  independentlyAttributedHere : Option (Nat × Nat)
  deriving Repr, FromJson, ToJson
def ordinaryHere (q : StatePreferredSource) : Option Nat := do
  guard (valid306 q.stateFacts)
  let ⟨here,all⟩ ← q.independentlyAttributedHere
  guard (0 < all && here ≤ all)
  return DRD.ratio here all (ordinary306 q.stateFacts)
theorem no_federal_source_import (s : PreferredSale) (p : Option (Nat × Nat)) :
    ordinaryHere ⟨{s with sourceUSAAtDistribution := true},p⟩ =
    ordinaryHere ⟨{s with sourceUSAAtDistribution := false},p⟩ := by rfl
def preferredHere : StatePreferredSource := ⟨saleOfPreferred,some (2,5)⟩
theorem apportioned_preferred : ordinaryHere preferredHere = some 2000 := by decide +kernel

inductive StockDistribution where
  | stock305 (item : StockPayout)
  | preferred306 (item : PreferredSale)
  | rights307 (item : DistributedRights)
  | source24456 (item : StatePreferredSource)
  deriving Repr, FromJson, ToJson
def stockPayoutPlan : StockDistribution → Plan Effect
  | .stock305 x => ⟨"US:305",stockRows x⟩
  | .preferred306 x => ⟨"US:306",preferredRows x⟩
  | .rights307 x => ⟨"US:307",basisRows x⟩
  | .source24456 x => ⟨"24456",
      [[clause True False (.instruction "Disregard §306(f) in the California corporation computation."),
        clause (ordinaryHere x).isSome False (.dollars ((ordinaryHere x).getD 0)),
        clause (ordinaryHere x).isNone False (.review "Establish state E&P, basis and an independent California source or apportionment share.")]]⟩
abbrev stockEntitlementsRule := readPlan stockPayoutPlan
theorem stockEntitlements_cases (k : String) (q : StockDistribution) (v : Judgments Effect) :
    resolve (stockEntitlementsRule k) q = some v ↔ permits (stockEntitlementsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
