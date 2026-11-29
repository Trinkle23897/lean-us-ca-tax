import TaxLaw.ProductionAllowance
namespace TaxLaw.ExpenseLaw
open Lean
open California (Date)
inductive LaterUse where
 | temporarilyIdle | anotherQPA | unproductive
 | nonqualifyingProductive | lossOfConsolidationOrControl | lesseeEndsQPA
 deriving DecidableEq, Repr, ToJson, FromJson

def LaterUse.triggers : LaterUse → Bool
 | .nonqualifyingProductive | .lossOfConsolidationOrControl | .lesseeEndsQPA => true
 | _ => false

/-- One portion of eligible property, one taxpayer, calendar years.
    Each history covers that same portion from service. Lease events
    refer only to the special leases recognized in Notice 2026-16.
    The ten-year window ends before the anniversary. -/
structure Change168 where
  placed : Date
  designatedBasis : Nat
  shareBP : Nat
  adjustedBasisOfShare : Nat
  events : List (Date × LaterUse)
  deriving Repr, ToJson, FromJson

def Change168.valid (x : Change168) :=
 x.placed.valid && 20250704<x.placed.stamp && x.shareBP>0 && x.shareBP≤10000 &&
 (x.events.all fun e => e.1.valid && x.placed.stamp≤e.1.stamp)

def Change168.whenLost (x : Change168) :=
  ((x.events.filter fun e => e.2.triggers && e.1.stamp<x.placed.stamp+100000).map
    fun e => e.1.stamp).min?

def CanRecapture (x : Change168) (n : Nat) :=
 ∃ e ∈ x.events, e.1.stamp=n ∧ n < x.placed.stamp+100000 ∧
   (e.2=.nonqualifyingProductive ∨ e.2=.lossOfConsolidationOrControl ∨ e.2=.lesseeEndsQPA)

theorem first_disqualified_use (x : Change168) (n : Nat) :
    x.whenLost=some n ↔ CanRecapture x n ∧ ∀ d, CanRecapture x d → n≤d := by
  have crit (r : LaterUse) : r.triggers ↔
      (r=.nonqualifyingProductive ∨ r=.lossOfConsolidationOrControl ∨ r=.lesseeEndsQPA) := by
    cases r <;> simp [LaterUse.triggers]
  have hits (v : Nat) : v ∈ ((x.events.filter fun e => e.2.triggers &&
      e.1.stamp<x.placed.stamp+100000).map fun e => e.1.stamp) ↔ CanRecapture x v := by
    simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,crit,CanRecapture]
    grind
  simp only [Change168.whenLost,List.min?_eq_some_iff,hits]

structure Restored where
  deemedDisposed : Nat
  ordinaryGain : Nat
  adjustedBasis : Nat
  depreciationRestart : Nat
  deriving DecidableEq, Repr, ToJson

def recoveryReceipt (x : Change168) (d : Nat) : Restored :=
  let gain := (x.designatedBasis*x.shareBP+5000)/10000-x.adjustedBasisOfShare
  ⟨d,gain,x.adjustedBasisOfShare+gain,d/10000*10000+101⟩

def changeUse (x : Change168) : Option (Option Restored) :=
 if x.valid then some (x.whenLost.map (recoveryReceipt x)) else none

def MustRestore (x : Change168) (r : Restored) :=
   CanRecapture x r.deemedDisposed ∧
   (∀ d, CanRecapture x d → r.deemedDisposed≤d) ∧
   r.adjustedBasis=max ((x.designatedBasis*x.shareBP+5000)/10000) x.adjustedBasisOfShare ∧
   r.ordinaryGain+x.adjustedBasisOfShare=r.adjustedBasis ∧
   r.depreciationRestart = (r.deemedDisposed/10000)*10000+101

theorem recapture_and_new_basis (x : Change168) (v : Option Restored) :
   changeUse x=some v ↔ x.valid ∧ ∀ r, v=some r ↔ MustRestore x r := by
  have one (r : Restored) : x.whenLost.map (recoveryReceipt x)=some r ↔ MustRestore x r := by
    obtain ⟨a,b,c,e⟩ := r
    simp [Option.map_eq_some_iff,MustRestore,recoveryReceipt,first_disqualified_use]
    grind
  by_cases ok : x.valid
  · simp only [changeUse,ok,ite_true,Option.some.injEq,true_and]
    constructor
    · rintro rfl
      exact one
    · intro h
      apply Option.ext
      exact fun r => (one r).trans (h r).symm
  · simp [changeUse,ok]

def newUse (day : Nat) : Change168 :=
  ⟨⟨2025,7,6⟩,800000,5000,0,[(⟨2035,7,day⟩,.nonqualifyingProductive),
                           (⟨2034,6,1⟩,.temporarilyIdle)]⟩

theorem ten_year_boundary :
  changeUse (newUse 5)=some (some ⟨20350705,400000,400000,20350101⟩) ∧
  changeUse (newUse 6)=some none := by decide +kernel
end TaxLaw.ExpenseLaw
