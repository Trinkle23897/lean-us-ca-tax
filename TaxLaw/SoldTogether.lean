import TaxLaw.ResidualAllocation
namespace TaxLaw.ReplacementLaw
open Lean
structure Acquisition where
 terms : Transfer1060
 otherLimitationsClearedAndAllValuesVerified : Bool
 considerationIncludingClassI : Nat
 classI : Nat
 fairValueOfEachAssetIItoVI : List (List Nat)
 noPositiveVIIUnlessGoodwillOrGoingConcern : Bool
 deriving Repr,ToJson,FromJson
structure Allocated where
 cashDeposits : Nat
 classesIItoVI : List AssignedClass
 classVII : Nat
 deriving DecidableEq,Repr,ToJson
def canUse (ca : Bool) (x : Acquisition) :=
 (assetDuties ca x.terms).any (fun v=>v.allocateForBasisAndGain338 && !v.agreementBindsBoth) &&
 x.otherLimitationsClearedAndAllValuesVerified && x.classI≤x.considerationIncludingClassI &&
 x.fairValueOfEachAssetIItoVI.length==5 && x.noPositiveVIIUnlessGoodwillOrGoingConcern
/-- Supply purchaser consideration and seller consideration separately.
    Cash, five ordered queues of class values, then the remainder. -/
def byClass (ca : Bool) (x : Acquisition) :=
 if canUse ca x then
   let p:=allocateOrder (x.considerationIncludingClassI-x.classI) x.fairValueOfEachAssetIItoVI
   some (Allocated.mk x.classI p.1 p.2)
 else none
def SevenClasses (ca : Bool) (p : Acquisition) (v : Allocated) :=
 canUse ca p ∧ v.cashDeposits=p.classI ∧
 InOrder (p.considerationIncludingClassI-p.classI) p.fairValueOfEachAssetIItoVI v.classesIItoVI v.classVII ∧
 v.cashDeposits+(v.classesIItoVI.map (·.total)).sum+v.classVII=p.considerationIncludingClassI ∧
 v.classesIItoVI.length=5
theorem residual_basis (ca : Bool) (p : Acquisition) (v : Allocated) :
 byClass ca p=some v ↔ SevenClasses ca p v := by
 rcases v with ⟨i,xs,b⟩
 have k:=all_consideration (p.considerationIncludingClassI-p.classI) b p.fairValueOfEachAssetIItoVI xs
 simp only [SevenClasses,←fill_each_class] at *
 simp [byClass,canUse];grind
def assetGroup (n : Nat) : Acquisition :=
 ⟨buyTrade,true,n,300,[[100],[100],[150],[500,250],[120]],true⟩
theorem last_class :
 (byClass false (assetGroup 1650)).map (·.classVII)=some 130 ∧
 (byClass true (assetGroup 1100)).map (fun v=>v.classesIItoVI.map (·.total))=some [100,100,150,450,0] ∧
 (byClass true (assetGroup 1100)).bind (fun v=>v.classesIItoVI[3]?)=some ⟨450,⟨750,[225000,112500]⟩⟩ := by decide +kernel
end TaxLaw.ReplacementLaw
