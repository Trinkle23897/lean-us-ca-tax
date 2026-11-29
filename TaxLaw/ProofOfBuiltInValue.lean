import TaxLaw.LastCInventory
namespace TaxLaw.SubSLaw
open Lean
/-- Zero proof and unresolved proof are different. If holding or
    values are still disputed, leave the bearing of the evidence
    unresolved. A replacement asset uses the proved original lot. -/
inductive EntryProof where
 | notPresent
 | presentWithValues (market adjusted : Nat)
 | substitutedFor (originalMarket originalBasis : Nat)
 | notEstablished
 | uncertain
 deriving Repr,ToJson,FromJson
structure AssetResult where
 how : EntryProof
 gainOrLoss : Int
 arisingPreviouslyWithoutSale : Int
 inRecognitionPeriod : Bool
 deriving Repr,ToJson,FromJson
def fromEntry (x : AssetResult) (m n : Nat) :=
 ((min x.gainOrLoss.toNat (m-n):Nat):Int) - (min (-x.gainOrLoss).toNat (n-m):Nat)
def recognized (q : AssetResult) : Option Int :=
 if !q.inRecognitionPeriod then some 0 else
 match q.how with
 | .uncertain=>none
 | .notPresent=>some q.arisingPreviouslyWithoutSale
 | .presentWithValues m n | .substitutedFor m n=>some (q.arisingPreviouslyWithoutSale+fromEntry q m n)
 | .notEstablished=>some (q.arisingPreviouslyWithoutSale+q.gainOrLoss.toNat)
def Presumed (x : AssetResult) (v : Int) :=
 let w:=v-x.arisingPreviouslyWithoutSale
 if !x.inRecognitionPeriod then v=0 else
 match x.how with
 | .uncertain=>False
 | .notPresent=>w=0
 | .presentWithValues m n | .substitutedFor m n=>
   if x.gainOrLoss<0 then -w=(min (-x.gainOrLoss).toNat (n-m):Nat) else
     w=(min x.gainOrLoss.toNat (m-n):Nat)
 | .notEstablished=>(x.gainOrLoss≥0 ∧ w=x.gainOrLoss) ∨ (x.gainOrLoss<0 ∧ w=0)
theorem asymmetric_burden (x : AssetResult) (v : Int) :
 recognized x=some v ↔ Presumed x v := by
 cases h:x.inRecognitionPeriod <;>cases s:x.how <;>
  simp [recognized,Presumed,h,s,fromEntry] <;>(try split) <;>omega
def twoEvidence (p : EntryProof) : AssetResult := ⟨p,-25000,5000,true⟩
structure EntryValues where
 totalEntryFMV : Nat
 totalBasisAtEntry : Nat
 adjustmentsOldAccrualItems : Int
 netRecognizedEarlier : Nat
 deriving Repr,ToJson,FromJson
def ceiling (x : EntryValues) :=
 (x.totalEntryFMV+x.adjustmentsOldAccrualItems-x.totalBasisAtEntry).toNat-x.netRecognizedEarlier
theorem remaining_ceiling (x : EntryValues) (v : Nat) :
 some (ceiling x)=some v ↔
    (v:Int)=max 0 ((x.totalEntryFMV:Int)-x.totalBasisAtEntry+x.adjustmentsOldAccrualItems-
                    x.netRecognizedEarlier) := by simp only [ceiling,Option.some.injEq];omega
end TaxLaw.SubSLaw
