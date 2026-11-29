import TaxLaw.CombinedAPIAmounts
namespace TaxLaw.StockExclusionLaw
open Lean
/-- Use the allocable portion only, including proportionate transfers
    to a passthrough or of an indirect interest. Net gains exclude
    §1.1061-4(b)(7). Reserve partial overlaps with subsection (a). -/
structure Related where
 apiOrDistributedPortfolio : Bool
 exchangeRecognizingGain : Bool
 family318 : Bool
 elapsedServiceYearsInCommonATB : Option Nat
 netLongRecognized : Nat
 ofWhichAlreadyConverted : Nat
 deemedGainOverOneAtMostThree : Nat
 deriving Repr,FromJson,ToJson
def forRelative (x : Related) :=
 x.family318 || x.elapsedServiceYearsInCommonATB.any (·≤3)
def transferred (ca : Bool) (x : Related) :=
 !ca && x.apiOrDistributedPortfolio && x.exchangeRecognizingGain && forRelative x
def shortToRelated (ca : Bool) (x : Related) :=
 let realized:=x.netLongRecognized-x.ofWhichAlreadyConverted
 let byStatute:=x.deemedGainOverOneAtMostThree-x.ofWhichAlreadyConverted
 if x.ofWhichAlreadyConverted>x.netLongRecognized then none
 else if !transferred ca x then some 0
 else if min realized byStatute==min realized x.deemedGainOverOneAtMostThree
      then some (min realized byStatute) else none

def HasEffect (ca : Bool) (x : Related) (v : Nat) :=
 x.ofWhichAlreadyConverted+v≤x.netLongRecognized ∧
 if transferred ca x then
   v=min (x.netLongRecognized-x.ofWhichAlreadyConverted)
         (x.deemedGainOverOneAtMostThree-x.ofWhichAlreadyConverted) ∧
   v=min (x.netLongRecognized-x.ofWhichAlreadyConverted) x.deemedGainOverOneAtMostThree
 else v=0
theorem added_only (ca : Bool) (x : Related) (v : Nat) :
 shortToRelated ca x=some v ↔ HasEffect ca x v := by
 cases h:transferred ca x <;>simp [shortToRelated,HasEffect,h] <;>grind
theorem timing_for_service (x : Related) :
 forRelative x ↔ x.family318 ∨ ∃ n≤3,x.elapsedServiceYearsInCommonATB=some n := by
 cases h:x.elapsedServiceYearsInCommonATB <;>simp [forRelative,h]
def serviceTo (n : Nat) : Related := ⟨true,true,false,some n,100,0,120⟩
theorem family_sale_and_gift :
 shortToRelated false (serviceTo 3)=some 100 ∧ shortToRelated false (serviceTo 4)=some 0 ∧
 shortToRelated false {serviceTo 4 with family318:=true,exchangeRecognizingGain:=false,netLongRecognized:=0}=some 0 ∧
 shortToRelated false {serviceTo 3 with ofWhichAlreadyConverted:=100}=some 0 ∧
 shortToRelated false {serviceTo 3 with ofWhichAlreadyConverted:=10,deemedGainOverOneAtMostThree:=40}=none :=
 by decide +kernel
end TaxLaw.StockExclusionLaw
