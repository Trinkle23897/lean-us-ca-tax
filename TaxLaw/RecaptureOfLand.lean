import TaxLaw.ReplacedRealty
import TaxLaw.FarmRecovery
namespace TaxLaw.AssetCharacterLaw
open Lean
open California (Date)
open Markets (Farm Terrain Entry DepletionCost)
/-- Recognition on a sale with no other relief. For §1255 use
    the last applicable certified payment date. -/
structure Field where
  purchased : Date
  sold : Date
  valueOrProceeds : Nat
  adjustedBasis : Nat
  terms : Farm
  previouslyOrdinary : Nat
  coveredSale : Bool
  deriving Repr,FromJson,ToJson

def fieldGain (x : Field) := x.valueOrProceeds-x.adjustedBasis
def scheduled (payments : Bool) (x : Field) :=
 if payments then Markets.costShareRate (Markets.yearOfSale x.terms.received x.sold)
 else Markets.conservationRate (Markets.yearOfSale x.purchased x.sold)
def validField (payments : Bool) (x : Field) :=
 x.coveredSale && Markets.possible x.purchased x.sold && x.previouslyOrdinary ≤ fieldGain x &&
 (if payments then Markets.costDates x.terms x.sold else x.previouslyOrdinary==0)
def land (payments : Bool) (x : Field) :=
 if validField payments x then some (scheduled payments x,
    if payments then Markets.sharedCost x.terms x.sold (fieldGain x) x.previouslyOrdinary
    else Markets.conserved x.purchased x.sold x.terms (fieldGain x))
 else none
theorem through_periods (b : Bool) (x : Field) (v : Nat × Nat) :
 land b x=some v ↔ validField b x ∧ v.1=scheduled b x ∧
   v.2+x.previouslyOrdinary≤fieldGain x ∧
   v.2=min (fieldGain x-x.previouslyOrdinary)
       (Markets.percentDollars (if b then x.terms.excluded126 else x.terms.taxpayer175) v.1) := by
 rcases v with ⟨r,u⟩
 by_cases h:validField b x
 · have y:x.previouslyOrdinary≤fieldGain x ∧ (¬b→x.previouslyOrdinary=0) := by
     cases b <;>simp [validField] at h <;>grind
   cases b <;>simp [land,h,scheduled,Markets.sharedCost,Markets.conserved] <;> grind
 · simp [land,h]

def minerals (q : Bool × DepletionCost × Nat) :=
 if Markets.validMinerals q.2.1 then some (if q.1 then min q.2.2 (Markets.mineralCost q.2.1) else 0) else none
theorem partial_sale (q : Bool × DepletionCost × Nat) (v : Nat) :
 minerals q=some v ↔ Markets.validMinerals q.2.1 ∧
 v≤q.2.2 ∧ (¬q.1→v=0) ∧ (q.1→v≤Markets.mineralCost q.2.1 ∧ (v=q.2.2 ∨ v=Markets.mineralCost q.2.1)) := by
 unfold minerals;grind

def wetland (q : Terrain × Int × Nat) :=
 if Markets.restricted q.1 && q.2.2≤q.2.1.toNat then
    some (Markets.specialLand q.2.1.toNat q.2.2 (-q.2.1).toNat) else none
theorem loss_long_gain_ordinary (q : Terrain × Int × Nat) (v : Entry) :
 wetland q=some v ↔ Markets.restricted q.1 ∧ q.2.2≤q.2.1.toNat ∧
 v.interest=0 ∧ v.capital.short=0 ∧ v.priorDepreciationAt25=0 ∧
 v.capital.long=min q.2.1 0 ∧ v.net+q.2.2=q.2.1 := by
 rcases v with ⟨o,i,⟨s,l⟩,c⟩
 simp [wetland,Markets.specialLand,Entry.net];grind
def conservation : Field :=
 ⟨⟨2018,4,23⟩,⟨2025,4,24⟩,45000,24000,⟨14000,⟨2018,10,12⟩,7200⟩,0,true⟩
def mineralShare (split : Bool) : Bool × DepletionCost × Nat :=
 (true,⟨48000,6000,2400,600,if split then some ⟨1,3⟩ else none⟩,30000)
end TaxLaw.AssetCharacterLaw
