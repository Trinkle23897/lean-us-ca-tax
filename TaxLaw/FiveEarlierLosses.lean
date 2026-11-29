import TaxLaw.IncomeVersusCarry
import TaxLaw.WoodCut
namespace TaxLaw.AssetCharacterLaw
open Lean
open Extraction (Pool Classification BusinessAsset)
deriving instance Repr,FromJson,ToJson for BusinessAsset

def tradeRule (x : BusinessAsset) := Extraction.on4797 x
theorem covered_kinds (x : BusinessAsset) (v : Bool) :
 some (tradeRule x)=some v ↔ (v=true ↔
   match x with
   | .ordinaryTrade t long barred => t ∧ long ∧ ¬barred
   | .qualified631 => True
   | .livestock large poultry use months => ¬poultry ∧ use ∧ 12≤months ∧ (large → 24≤months)
   | .cropWithLand b y p => b ∧ y ∧ p) := by
 cases v <;>cases x <;>simp [tradeRule,Extraction.on4797] <;>grind

/-- Oldest first, including years with no loss. -/
def exhaust (n : Nat) : List Nat → List Nat
 | [] => []
 | x::xs => (x-n)::exhaust (n-x) xs

theorem losses_left (xs : List Nat) (n : Nat) :
   (exhaust n xs).sum=xs.sum-n ∧ (exhaust n xs).length=xs.length := by
 induction xs generalizing n <;> simp_all [exhaust];omega

theorem oldest_first (xs : List Nat) (n i : Nat) :
 (List.take i (exhaust n xs)).sum=(xs.take i).sum-n := by
 induction xs generalizing i n with
 | nil => simp [exhaust]
 | cons x xs ih =>
   cases i with
   | zero => simp
   | succ k => simp [exhaust,ih];omega

structure Recaptured where
 year : Classification
 expires : Nat
 eligibleNextYear : List Nat
 deriving Repr,DecidableEq,ToJson

/-- Year-specific gains, losses and disaster net are only recognized
    amounts after ordinary recapture and other applicable restrictions. -/
def prior (x : Pool) := x.priorRemainingOldestFirst
def currentYear (x : Pool) :=
 let t := Extraction.netBusiness x
 let rem := exhaust t.recharacterized (prior x)
 Recaptured.mk t (rem.headD 0) (rem.drop 1 ++ [(-t.recognizedPool).toNat])

def history (x : Pool) := if (prior x).length=5 then some (currentYear x) else none
theorem new_window (x : Pool) (v : Recaptured) :
 history x=some v ↔ (prior x).length=5 ∧ v=currentYear x ∧ v.eligibleNextYear.length=5 ∧
   v.year.ordinary + v.year.longTerm = x.otherNet+x.casualtyGains-x.casualtyLosses ∧
   v.year.recharacterized=min (prior x).sum (v.year.recognizedPool.toNat) ∧
   v.eligibleNextYear.sum+v.expires+v.year.recharacterized=(prior x).sum+(-v.year.recognizedPool).toNat := by
 by_cases p:(prior x).length=5
 · simp only [history,p,true_and,↓reduceIte,Option.some.injEq]
   constructor
   · rintro rfl
     let t:=Extraction.netBusiness x
     have k: t.recharacterized=min (prior x).sum t.recognizedPool.toNat := Nat.min_comm ..
     obtain ⟨s,l⟩:=losses_left (prior x) t.recharacterized
     refine ⟨rfl,?_,Extraction.reconciles _,k,?_⟩
     · simp only [currentYear,List.length_append,List.length_drop,List.length_singleton]
       change (exhaust t.recharacterized (prior x)).length-1+1=5; omega
     change ((exhaust t.recharacterized (prior x)).drop 1 ++ [(-t.recognizedPool).toNat]).sum+
       (exhaust t.recharacterized (prior x)).headD 0+t.recharacterized=(prior x).sum+(-t.recognizedPool).toNat
     cases e:exhaust t.recharacterized (prior x) <;> simp [e] at s l ⊢ <;> omega
   · exact fun h=>h.1.symm
 · simp [history,p]

def inThisYear (n : Int) : Pool := ⟨2600,5400,n,[2900,0,6200,500,0]⟩
end TaxLaw.AssetCharacterLaw
