import TaxLaw.ImposedAtRetail
namespace TaxLaw.GoodsLaw
open Lean
open SalesAct (RevenueFund Reserve Flight)
open California (Date)
deriving instance Repr,ToJson,FromJson for RevenueFund
deriving instance Repr,ToJson,FromJson for Reserve
deriving instance Repr,ToJson,FromJson for Flight

def Frozen (x : RevenueFund) :=
  20110701 ≤ x.transactionDate.stamp ∧ x.transactionDate.stamp ≤ 20160630 ∧
   x.directorFindsExcess2011Through2016
theorem no_adjustment (x : RevenueFund) : SalesAct.freezeAllocation x ↔ Frozen x := by
   simp [SalesAct.freezeAllocation,Frozen]; grind
-- none as an effect means already fulfilled. Outer none withholds
-- judgment on applicability to dates preceding the 2011 fund.
def earmark (x : RevenueFund) :=
   if x.transactionDate.valid && 20110701 ≤ x.transactionDate.stamp
   then some (SalesAct.publicSafety x) else none
theorem deposit_public_safety_only (x : RevenueFund) (v : Option Nat) :
    earmark x = some v ↔ x.transactionDate.valid ∧ 20110701 ≤ x.transactionDate.stamp ∧
    ((Frozen x ∧ v = none) ∨ (¬Frozen x ∧
             v = some (x.netAt10625PPM-x.newTaxDeposited))) := by
   simp [earmark,SalesAct.publicSafety,←no_adjustment]; grind
def imposedLocally (x : RevenueFund) :=
   if x.transactionDate.valid && x.noticeOfFinalAdverseDecision.all Date.valid then
      some (if SalesAct.realignment x then some (SalesAct.localFund x) else none) else none
def StillImposed (x : RevenueFund) :=
  19910715 ≤ x.transactionDate.stamp ∧ ∀ d, x.noticeOfFinalAdverseDecision = some d →
     x.transactionDate.stamp < (SalesAct.nextQuarter d).stamp
theorem half_to_local_fund (x : RevenueFund) (v : Option (Nat × String × Bool)) :
    imposedLocally x = some v ↔ x.transactionDate.valid ∧ x.noticeOfFinalAdverseDecision.all Date.valid ∧
      ((¬StillImposed x ∧ v = none) ∨
      (StillImposed x ∧ v = some (5000,"W&I §17600",SalesAct.freezeAllocation x))) := by
   have r : SalesAct.realignment x ↔ StillImposed x := by
       cases k : x.noticeOfFinalAdverseDecision <;> simp [StillImposed,SalesAct.realignment,k]
   simp [imposedLocally,SalesAct.localFund,←r];grind
def November (z : Reserve) :=
   (2001 ≤ z.yearOfCertificate ∧ z.directorFoundThreePercentExcludingTax ∧
     z.mayRevisionForecast ≤ z.mayThroughSeptemberActual) ∨
   (z.forecastGeneral < 25*z.forecastBalanceExcludingQuarterCent ∧
     (¬z.operativeThisNov ∨ z.formerGeneral < 25*z.formerBalance))
def certified (z : Reserve) : Option (Date × Date × Nat) :=
  if z.yearOfCertificate < 1993 || (z.yearOfCertificate == 1993 && !z.operativeThisNov) then none
  else some (⟨z.yearOfCertificate,11,1⟩,⟨z.yearOfCertificate+1,1,1⟩,if SalesAct.nextJan z then 2500 else 0)
theorem certify_to_governor_legislature_board (z : Reserve) (v : Date × Date × Nat) :
    certified z = some v ↔ 1993 ≤ z.yearOfCertificate ∧
    (z.yearOfCertificate = 1993 → z.operativeThisNov) ∧
    v.1 = ⟨z.yearOfCertificate,11,1⟩ ∧ v.2.1 = ⟨z.yearOfCertificate+1,1,1⟩ ∧
     ((November z ∧ v.2.2 = 0) ∨ (¬November z ∧ v.2.2 = 2500)) := by
  have t : SalesAct.nextJan z ↔ ¬November z := by
      simp [November,SalesAct.nextJan,SalesAct.switchOff];grind
  obtain ⟨a,b,c⟩ := v
  unfold certified; grind
def quarterCent (p : Date × Bool) :=
   if p.1.valid then some (if SalesAct.coveredQuarter p then 2500 else 0) else none
theorem additional_during_operative_period (p : Date × Bool) (v : Nat) :
   quarterCent p = some v ↔ p.1.valid ∧
    ((19910715 ≤ p.1.stamp ∧ p.2 ∧ v = 2500) ∨ ((p.1.stamp < 19910715 ∨ ¬p.2) ∧ v = 0)) := by
  simp [quarterCent,SalesAct.coveredQuarter];grind
end TaxLaw.GoodsLaw
