import TaxLaw.WithinAPartnership
namespace TaxLaw.BarrierLaw
open Lean
/-- The 2025 amendment is keyed to performance or transfer,
    not payment. A characterization under the earlier language must
    be established separately. See P.L. 119-21 §70602(b),(c). -/
structure Deal where
 dayOfPerformanceOrTransfer : California.Date
 directOutsidePartnershipCapacity : Bool
 servicesOrPropertyToFirm : Bool
 relatedAllocationAndDistribution : Bool
 characterizedAsNonmember : Bool
 transfersBothWays : Bool
 characterizedAsSaleOrExchange : Bool
 counterpartyAnotherPartner : Bool
 regulationAllowsEarlier : Option Bool
 secretaryExceptsNewer : Option Bool
 deriving Repr,ToJson,FromJson
inductive Capacity
 | notReclassified | outsideAsToEntity | betweenPartners | reconcile
 deriving DecidableEq,Repr,ToJson
def reclassify (q : Deal) (ok : Bool) :=
 let exchange:=ok && q.transfersBothWays && q.characterizedAsSaleOrExchange
 let outside:=q.directOutsidePartnershipCapacity ||
    (ok && q.servicesOrPropertyToFirm && q.relatedAllocationAndDistribution && q.characterizedAsNonmember)
 if exchange && q.counterpartyAnotherPartner then
    if outside then Capacity.reconcile else .betweenPartners
 else if outside || exchange then .outsideAsToEntity else .notReclassified
def characterization (old : Bool) (q : Deal) :=
 let resolved:=if old then q.regulationAllowsEarlier else q.secretaryExceptsNewer.map (!·)
 resolved.bind fun b=>
  let k:=reclassify q b
  if k=.reconcile then none else some k
def paymentsNow (ca : Bool) (x : Deal) : Option Capacity :=
 if x.dayOfPerformanceOrTransfer.valid2025 then
    characterization (ca || x.dayOfPerformanceOrTransfer.stamp≤20250704) x
 else none
def contemporaneous (x : Deal) : Option Capacity :=
 if x.dayOfPerformanceOrTransfer.valid2025 && x.dayOfPerformanceOrTransfer.stamp≤20250704 then
    characterization true x
 else none
theorem wording_controls (ca : Bool) (q : Deal) (c : Capacity) :
 paymentsNow ca q=some c ↔ q.dayOfPerformanceOrTransfer.valid2025 ∧ c≠.reconcile ∧
  ∃ b, (( (ca ∨ q.dayOfPerformanceOrTransfer.stamp≤20250704) ∧ q.regulationAllowsEarlier=some b) ∨
     (¬ca ∧ 20250704<q.dayOfPerformanceOrTransfer.stamp ∧ q.secretaryExceptsNewer=some (!b))) ∧
     c=reclassify q b := by
 have flip (b : Bool) : q.secretaryExceptsNewer.map (!·)=some b ↔ q.secretaryExceptsNewer=some (!b) := by
   cases b <;>cases q.secretaryExceptsNewer <;>simp
 by_cases prev : ca=true ∨ q.dayOfPerformanceOrTransfer.stamp≤20250704 <;>
  simp [paymentsNow,characterization,Option.bind_eq_some_iff,prev,flip] <;>grind
theorem prior_performance (q : Deal) (c : Capacity) :
 contemporaneous q=some c ↔ q.dayOfPerformanceOrTransfer.stamp≤20250704 ∧
   paymentsNow false q=some c := by
 simp [contemporaneous,paymentsNow];grind
theorem transfer_between_members (q : Deal) (allowed : Bool) :
 reclassify q allowed=.betweenPartners ↔
  allowed ∧ q.transfersBothWays ∧ q.characterizedAsSaleOrExchange ∧ q.counterpartyAnotherPartner ∧
  ¬q.directOutsidePartnershipCapacity ∧
  ¬(q.servicesOrPropertyToFirm ∧ q.relatedAllocationAndDistribution ∧ q.characterizedAsNonmember) := by
 simp [reclassify];grind
def servicesInJuly (d : Nat) : Deal :=
 ⟨⟨2025,7,d⟩,false,true,true,true,false,false,false,none,some false⟩
end TaxLaw.BarrierLaw
