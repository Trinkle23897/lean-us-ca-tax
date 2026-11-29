import TaxLaw.RedemptionPriority
namespace TaxLaw.ReplacementLaw
open Lean
/-- 26 CFR §1.1059A-1(c). Work in any common minor unit.
    Allowable (c)(2) charges are independently substantiated.
    The unchanged part represents U.S. goods returned. -/
structure Entry where
 sameLawConfirmedForState : Bool
 filedEntryForReleaseFromCustoms : Bool
 controlledTransactionDirectOrIndirect : Bool
 adValoremDuty : Bool
 claimedAfterRebatesAnd482 : Nat
 fullCustoms : Nat
 usGoodsReturnedIncluded : Nat
 allowableNotIncluded : Nat
 offsettingNotIncluded : Nat
 deriving Repr,ToJson,FromJson
structure CostLimit where
 limitedBy1059A : Bool
 dutiableCeilingNumerator : Nat
 allowedTotalNumerator : Nat
 denominator : Nat
 deriving Repr,DecidableEq,ToJson
def subjectEntry (p : Entry) :=
 p.filedEntryForReleaseFromCustoms && p.controlledTransactionDirectOrIndirect && p.adValoremDuty
def adjustableLimit (p : Entry) :=
 (p.fullCustoms+(p.allowableNotIncluded-p.offsettingNotIncluded))*(p.fullCustoms-p.usGoodsReturnedIncluded)
def importBasis (ca : Bool) (p : Entry) :=
 if ca && !p.sameLawConfirmedForState then none
 else if !subjectEntry p then some (CostLimit.mk false 0 p.claimedAfterRebatesAnd482 1)
 else if p.usGoodsReturnedIncluded≥p.fullCustoms then none
 else
   let m:=adjustableLimit p
   let c:=p.claimedAfterRebatesAnd482
   let n:=min (c*(p.fullCustoms-p.usGoodsReturnedIncluded)) m
   some (CostLimit.mk true m (n+c*p.usGoodsReturnedIncluded) p.fullCustoms)

def Imported (ca : Bool) (p : Entry) (v : CostLimit) :=
 (ca → p.sameLawConfirmedForState) ∧
 (v.limitedBy1059A=true ↔ p.filedEntryForReleaseFromCustoms ∧ p.controlledTransactionDirectOrIndirect ∧ p.adValoremDuty) ∧
 (¬v.limitedBy1059A → v=⟨false,0,p.claimedAfterRebatesAnd482,1⟩) ∧
 (v.limitedBy1059A →
   p.usGoodsReturnedIncluded<p.fullCustoms ∧ v.denominator=p.fullCustoms ∧
   v.dutiableCeilingNumerator=adjustableLimit p ∧
   v.allowedTotalNumerator=min (p.claimedAfterRebatesAnd482*v.denominator)
      (v.dutiableCeilingNumerator+p.claimedAfterRebatesAnd482*p.usGoodsReturnedIncluded))
theorem dutiable_portion (ca : Bool) (p : Entry) (v : CostLimit) :
 importBasis ca p=some v ↔ Imported ca p v := by
 have alloc (c a b r : Nat) (h:b<a) :
     min (c*(a-b)) r+c*b=min (c*a) (r+c*b) := by
   have k:c*(a-b)+c*b=c*a:=by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
   omega
 have :=alloc p.claimedAfterRebatesAnd482 p.fullCustoms p.usGoodsReturnedIncluded (adjustableLimit p)
 cases v; simp [importBasis,Imported,subjectEntry];grind
theorem no_upward_adjustment (ca : Bool) (p : Entry) (v : CostLimit) (h : importBasis ca p=some v) :
 v.denominator>0 ∧ v.allowedTotalNumerator≤p.claimedAfterRebatesAnd482*v.denominator := by
 have t:=(dutiable_portion ..).mp h
 cases b:v.limitedBy1059A <;>simp [Imported,b] at t <;>grind
def returnedGoods (adjusted : Bool) : Entry :=
 ⟨true,true,true,true,11000,10000,2000,if adjusted then 1000 else 0,0⟩
def freight (rebate : Bool) : Entry :=
 ⟨true,true,true,true,if rebate then 1950 else 2150,2000,0,150,if rebate then 200 else 0⟩
def coveredUnits (x : Entry) := (importBasis false x).map fun t =>
 (t.dutiableCeilingNumerator/t.denominator,t.allowedTotalNumerator/t.denominator,t.allowedTotalNumerator%t.denominator)
theorem american_goods_returned :
 coveredUnits (freight false)=some (2150,2150,0) ∧ coveredUnits (freight true)=some (2000,1950,0) ∧
 coveredUnits (returnedGoods false)=some (8000,10200,0) ∧ coveredUnits (returnedGoods true)=some (8800,11000,0) ∧
 coveredUnits ⟨true,true,true,true,9000,10000,0,0,1000⟩=some (10000,9000,0) ∧
 importBasis false ⟨true,true,true,false,5000,0,0,0,0⟩=some ⟨false,0,5000,1⟩ := by decide +kernel
end TaxLaw.ReplacementLaw
