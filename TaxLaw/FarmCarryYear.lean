import TaxLaw.WellsAndStock
namespace TaxLaw.FinancingLaw
open Lean
open Alt
structure Syndicate where
 corporation : Bool
 farmingSyndicate461 : Bool
 farming : Bool
 passive469 : Bool
 priorDisallowed58a : Nat
 resultAfter56and57 : Int
 disposedEntirely : Bool
 otherwiseAllowableUponSale : Nat
 deriving Repr,FromJson,ToJson
def toFarm (x : Syndicate) : Farm :=
 ⟨x.resultAfter56and57 - x.priorDisallowed58a,
   x.farmingSyndicate461 || (x.farming && x.passive469), x.disposedEntirely⟩
def shelter58 (x : Syndicate) :=
 let f:=toFarm x
 (farmLoss x.corporation f, if !x.corporation && f.shelterSyndicateOrPassive && f.entireInterestDisposed
 then min x.otherwiseAllowableUponSale (-f.netAfterEarlierLoss).toNat else 0)
theorem full_interest_loss (x : Syndicate) (v : Nat × Nat) :
 some (shelter58 x) = some v ↔
 let loss:=(x.priorDisallowed58a - x.resultAfter56and57).toNat
 if x.corporation || (!x.farmingSyndicate461 && (!x.farming || !x.passive469)) then v=(0,0)
 else if x.disposedEntirely then v=(0,min loss x.otherwiseAllowableUponSale)
 else v=(loss,0) := by
 simp [shelter58,toFarm,farmLoss,Nat.min_comm];grind
-- Only the stated §58 modifications, with the §469 bucket
-- already determined. Do not include a farm loss twice.
structure LossLimits where
 totalFarmBeforeInsolvency : Nat
 otherPassiveLoss469Post56and57IncludingHousingInterest : Nat
 qualifiedInterestIncluded : Nat
 liabilitiesAtClose : Nat
 fairValueAtClose : Nat
 insolvencyAllocatedToFarm? : Option Nat
 deriving Repr,FromJson,ToJson
def outstandingLoss (x : LossLimits) : Option (Nat × Nat) :=
 let f:=x.totalFarmBeforeInsolvency
 let p:=x.otherPassiveLoss469Post56and57IncludingHousingInterest-x.qualifiedInterestIncluded
 let i:=min (f+p) (insolvent x.liabilitiesAtClose x.fairValueAtClose)
 let lo:=i-p
 let hi:=min i f
 let a:=x.insolvencyAllocatedToFarm?.getD lo
 if (x.insolvencyAllocatedToFarm?.isNone && lo≠hi) || a<lo || a>hi then none
 else some (f-a,p-(i-a))
def FarmLossBalance (x : LossLimits) (u : Nat × Nat) :=
 let f:=x.totalFarmBeforeInsolvency
 let p:=x.otherPassiveLoss469Post56and57IncludingHousingInterest-x.qualifiedInterestIncluded
 let offset:=min (f+p) (x.liabilitiesAtClose-x.fairValueAtClose)
 u.1≤f ∧ u.2≤p ∧ u.1+u.2+offset=f+p ∧
 (match x.insolvencyAllocatedToFarm? with
 | some a=>u.1+a=f
 | none=>offset-p=min f offset)
theorem carry_to_first_year (x : LossLimits) (v : Nat × Nat) :
 outstandingLoss x=some v ↔ FarmLossBalance x v := by
 rcases v with ⟨f,p⟩
 simp only [outstandingLoss,insolvent,FarmLossBalance]
 cases x.insolvencyAllocatedToFarm? <;> simp <;> grind
def cropSale (sale : Bool) : Syndicate := ⟨false,false,true,true,16000,4000,sale,7000⟩
end TaxLaw.FinancingLaw
