import TaxLaw.RelatedBuybacks

namespace TaxLaw.Payout
open Lean SourceReading

structure StockDividend where
  cashOrPropertyOptionAnyOwner : Bool
  somePropertyAndOthersIncreasedProportion : Bool
  mixedCommonAndPreferredToCommonOwners : Bool
  onPreferredNotPureConversionAdjustment : Bool
  convertiblePreferredNotShownSafe : Bool
  deriving Repr, FromJson, ToJson

def ordinary301 (x : StockDividend) :=
  x.cashOrPropertyOptionAnyOwner || x.somePropertyAndOthersIncreasedProportion ||
    x.mixedCommonAndPreferredToCommonOwners || x.onPreferredNotPureConversionAdjustment ||
    x.convertiblePreferredNotShownSafe

def inStock : Article "US:305" := ⟨checked (fun _ => true) ordinary301 (fun _ => "305a")
  (fun _ => "301") (fun x => if ordinary301 x then "301" else "305a") (fun _ _ => rfl)⟩

inductive Transaction where
  | soldOrExercisedRights (elect : Bool) (priceIfExercised : Option Nat)
  | expiredRights
  | stock
  deriving Repr, ToJson, FromJson

structure Division where
  status : StockDividend
  oldFMVCents : Nat
  newFMVCents : Nat
  originalBasisCents : Nat
  event : Transaction
  allRightsSameDispositionAndElectionVerified : Bool
  deriving Repr, FromJson, ToJson

def divide (x : Division) :=
  match x.event with
  | .soldOrExercisedRights elect _ => elect || 20*x.newFMVCents ≥ 3*x.oldFMVCents
  | .expiredRights => false
  | .stock => true

def shifted (x : Division) :=
  if divide x then
    min x.originalBasisCents (DRD.ratio x.newFMVCents (x.oldFMVCents+x.newFMVCents) x.originalBasisCents) else 0

def costs : Article "US:307" := ⟨direct (fun x => !ordinary301 x.status &&
  x.oldFMVCents+x.newFMVCents > 0) (fun x => (x.originalBasisCents-shifted x,shifted x))⟩

theorem exact_cost (x : Division) :
    x.originalBasisCents-shifted x+shifted x = x.originalBasisCents := by
  unfold shifted; split <;> omega

structure Respective where
  initialBasisCents : Nat
  remainingOldCents : Nat
  allocatedNewCents : Nat
  exercisedBasisCents : Option Nat
  deriving Repr, ToJson, DecidableEq

def allocate (x : Division) : Except String Respective := do
  if !x.allRightsSameDispositionAndElectionVerified || x.oldFMVCents == 0 || ordinary301 x.status then
    throw "Review taxable stock dividend, old stock value, distribution of rights and election"
  let n := shifted x
  let cost := match x.event with
    | .soldOrExercisedRights _ paid => paid.map (·+n)
    | _ => none
  return ⟨x.originalBasisCents,x.originalBasisCents-n,n,cost⟩

def abc (elect : Bool) (value := 3000) : Division :=
  ⟨⟨false,false,false,false,false⟩,300000,value,220000,
    .soldOrExercisedRights elect (some 26000),true⟩

theorem rights_550 :
    (allocate (abc true)).toOption = some ⟨220000,217822,2178,some 28178⟩ ∧
    shifted (abc false) = 0 := by decide +kernel

structure Tainted where
  hits306cOriginAfterModifications : Bool
  hypotheticalDividend : Nat
  redeemed : Bool
  saleEndsAllIncluding318ToIndependent : Bool
  meets302b3Or4 : Bool
  completeLiquidation : Bool
  noAvoidanceEstablished : Bool
  /-- Only portion left after any separate nonrecognition. -/
  realized : Nat
  basis : Nat

def affects306 (x : Tainted) :=
  x.hits306cOriginAfterModifications && x.hypotheticalDividend > 0 &&
    !x.noAvoidanceEstablished &&
    (if x.redeemed then !x.meets302b3Or4 && !x.completeLiquidation
     else !x.saleEndsAllIncluding318ToIndependent)

inductive Disposition where
  | otherLaw | remit301 (amount : Nat) | incomeThenGain (ordinary saleGain : Nat)
  deriving DecidableEq

def onSale (x : Tainted) : Disposition :=
  if !affects306 x then .otherLaw
  else if x.redeemed then .remit301 x.realized
  else .incomeThenGain (min x.hypotheticalDividend x.realized) (x.realized-x.hypotheticalDividend-x.basis)

def preferredSale : Article "US:306" := ⟨direct (fun _ => true) onSale⟩

theorem no_prior_distribution (x : Tainted) (zero : x.hypotheticalDividend = 0) :
    onSale x = .otherLaw := by simp [onSale,affects306,zero]

end TaxLaw.Payout
