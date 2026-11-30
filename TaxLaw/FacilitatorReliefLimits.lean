import TaxLaw.FacilitatedSales
namespace TaxLaw.RetailTransactionsLaw
open Lean
deriving instance Repr,ToJson,FromJson for Shops.PlatformError

/-- Amounts available under §6047 only. The aggregate and prior
    awards belong to the same statutory period. The §6046 transfer
    is separately determined. Fee claims use 2022 or later periods. -/
structure ErrorClaim where
   claim : Shops.PlatformError
   part30Fee : Bool
   liabilityShiftedToSellerUnder6046 : Bool
   deriving Repr,ToJson,FromJson

structure HistoricRelief where
   platformReliefCents : Nat
   sellerReliefCents : Nat
   stillOwedOnCollectedAmounts : Nat
   departmentMayPrescribeClaimMethod : Bool
   deriving Repr,ToJson,DecidableEq

def eligiblePeriod (x : ErrorClaim) :=
   x.claim.whenMade.valid && x.claim.whenMade.stamp≥20191001 &&
   (!x.part30Fee || x.claim.whenMade.year≥2022)

def relief (x : ErrorClaim) : Option HistoricRelief :=
   let r := Shops.possible x.claim
   if eligiblePeriod x then
      some ⟨r,if x.liabilityShiftedToSellerUnder6046 then 0 else r,
             x.claim.collectedUnremittedCents,true⟩ else none

theorem collection_and_separate_statutes (x : ErrorClaim) (r : HistoricRelief) :
   relief x=some r ↔
     let c := x.claim
     let cap := Shops.percent c.whenMade*c.eligibleTaxAndFeeCentsAllUnrelated/100
     eligiblePeriod x ∧
     r.platformReliefCents=(if c.otherUnrelatedSeller ∧ c.satisfactoryGoodFaithNotSourcing then
                               min c.uncollectedCents (cap-c.reliefAlreadyGranted) else 0) ∧
     r.sellerReliefCents=(if x.liabilityShiftedToSellerUnder6046 then 0 else r.platformReliefCents) ∧
     r.stillOwedOnCollectedAmounts=c.collectedUnremittedCents ∧ r.departmentMayPrescribeClaimMethod := by
   cases r; simp [relief,Shops.possible];grind

theorem no_2025_fallback (q : ErrorClaim) (r : HistoricRelief)
   (d : q.claim.whenMade.year≥2023) (h : relief q=some r) :
    r.platformReliefCents=0 ∧ r.sellerReliefCents=0 := by
    simp [relief,Shops.expired_relief q.claim d] at h
    grind

structure Operation where
   day : California.Date
   invalidityElsewhere : Bool
   independentEffectPossible : Bool
   deriving Repr,ToJson,FromJson

def severable (x : Operation) :=
    if x.day.valid then some (x.day.stamp≥20191001 && (!x.invalidityElsewhere || x.independentEffectPossible))
    else none

theorem operative_and_severable (x : Operation) (v : Bool) :
    severable x=some v ↔ x.day.valid ∧
       (v ↔ x.day.stamp≥20191001 ∧ (x.invalidityElsewhere → x.independentEffectPossible)) := by
    simp [severable];grind

def errorFile (year : Nat) (transferred : Bool) : ErrorClaim :=
    ⟨⟨⟨year,12,31⟩,true,true,200000,500,10000,1800⟩,false,transferred⟩
end TaxLaw.RetailTransactionsLaw
