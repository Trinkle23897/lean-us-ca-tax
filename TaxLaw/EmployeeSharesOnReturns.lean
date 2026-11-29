import TaxLaw.SaleOrLaterTransfer
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (EmployeeSale Jurisdiction)
structure OwnerSale where
 facts : EmployeeSale
 wages : Nat
 onlyTheseLongTermGainsSameBasisNoOtherExclusion : Bool
 deriving Repr,ToJson,FromJson
def scope (x : OwnerSale) :=
 x.onlyTheseLongTermGainsSameBasisNoOtherExclusion && !x.facts.inCGross && x.facts.longGain>0
def declared (x : OwnerSale) (a b : Reductions) :=
 let book n:=Markets.categorized true (Int.ofNat n)
 Markets.passive (StockExclusionLaw.worker x.wages) (Markets.dual (book a.recognized) (book b.recognized))
structure StockTransfer where
 us : Reductions
 ca : Reductions
 owner : Personal.Output
 deriving Repr,ToJson
def toCooperative (p : OwnerSale) : Except String StockTransfer := do
 if !scope p then throw "Confirm sole investment sale by a single California resident and eligible gain category."
 let some u:=purchases .federal p.facts | throw "Check election, qualified securities, and replacement acquisitions."
 let some c:=purchases .individualCA p.facts | throw "Check state stock sale conditions."
 let v ← declared p u c
 if !StockExclusionLaw.checked p.wages u.recognized c.recognized v then
    throw "Reconcile both sides of the gain, net investment income, and AGI."
 return ⟨u,c,v⟩
def BothHolders (p : OwnerSale) (v : StockTransfer) :=
 let s:=p.facts
 scope p ∧ ProperShares .federal s v.us ∧ ProperShares .individualCA s v.ca ∧
 declared p v.us v.ca=.ok v.owner ∧ StockExclusionLaw.checked p.wages v.us.recognized v.ca.recognized v.owner ∧
 v.owner.california.worldAGI-v.owner.federal.line.agi=(v.us.delayed:Int)-v.ca.delayed ∧
 v.us.denominator=v.ca.denominator
theorem shares_reinvested (p : OwnerSale) (v : StockTransfer) :
 toCooperative p=.ok v ↔ BothHolders p v := by
 constructor
 · intro h
   cases t:scope p <;>simp [toCooperative,t] at h
   · cases h
   cases u:purchases .federal p.facts <;>simp [u] at h
   cases c:purchases .individualCA p.facts <;>simp [c] at h
   rename_i f s
   cases w:declared p f s <;>simp only [w,Bind.bind,Except.bind] at h
   · cases h
   rename_i y
   split at h
   · cases h
   have ok:StockExclusionLaw.checked p.wages f.recognized s.recognized y:=by grind
   cases h
   have fu:=(recognized_and_reduced ..).mp u
   have ca:=(recognized_and_reduced ..).mp c
   refine ⟨t,fu,ca,w,ok,?_,?_⟩
   · simp only [StockExclusionLaw.checked,Bool.and_eq_true,beq_iff_eq] at ok
     have k:=fu.2.2.1
     have n:=ca.2.2.1
     dsimp;omega
   · exact fu.2.2.2.2.2.1.trans ca.2.2.2.2.2.1.symm
 · rintro ⟨t,u,c,w,g,_⟩
   have f:=(recognized_and_reduced ..).mpr u
   have s:=(recognized_and_reduced ..).mpr c
   simp only [toCooperative,t,f,s,w,g,Bool.not_true,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]
   rfl
def members (all : Bool) : OwnerSale := ⟨refiner (if all then 1000000 else 999999),170000,true⟩
def ownerBreakdown (p : OwnerSale) := (toCooperative p).toOption.map fun r=>
 (r.us.delayed,r.ca.delayed,r.owner.federal.line.niit,r.owner.federal.line.netTax,r.owner.california.netTax)
def planSale : OwnerSale := ⟨toPlan,170000,true⟩
def uncertainS : EmployeeSale :=
 {toPlan with purchases := [{buyEmployee 10 2 260000 with replacementIssuerC:=false}]}
set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem buyer_changes_both_returns :
 ownerBreakdown (members true)=some (150000,0,0,31367,26445) ∧
 ownerBreakdown (members false)=some (0,0,4940,58807,26598) ∧
 ownerBreakdown planSale=some (150000,150000,0,31367,12495) ∧
 purchases .individualCA uncertainS=none ∧
 (purchases .federal uncertainS).map Reductions.delayed=some 160000 := by decide +kernel
end TaxLaw.ExchangeGainLaw
