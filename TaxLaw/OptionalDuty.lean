import TaxLaw.OptionalBasis
import TaxLaw.RetailChecks
namespace TaxLaw.OptionalSales
open Lean
structure Paid where
  id : Nat
  item : Item
  seller : Retail.Transaction2025
  receiptVerifiedPersonalSeparatelyStatedOrUseTax : Bool
  paymentOn : Date
  amountActuallyPaidCents : Nat
  deriving Repr,ToJson,FromJson

def origin (s : Retail.Situs) : Nature :=
  match s with
  | .soldAndTakenHere => .retail true
  | .purchasedOutsideUsedHere => .useOrStorageOrConsumption true

def consumer (p : Paid) (v : Retail.Duty) : Charge :=
  ⟨p.id,p.paymentOn,p.item,true,true,false,true,origin p.seller.site,v.tax.ratePPM,
   v.tax.ratePPM,v.tax.baseCents,p.amountActuallyPaidCents,0⟩

def documented (p : Paid) (v : Retail.Duty) :=
  p.receiptVerifiedPersonalSeparatelyStatedOrUseTax && p.paymentOn.valid2025 &&
    v.tax.partialBaseCents == 0 && p.seller.paidToOtherState == 0 &&
    p.amountActuallyPaidCents == v.tax.netCents && v.buyerUseOutstanding == 0 &&
    reconciled (consumer p v)

theorem payment_only (p : Paid) (v : Retail.Duty) (ok : documented p v) :
    p.amountActuallyPaidCents = v.tax.netCents ∧ v.buyerUseOutstanding = 0 ∧
    actual (consumer p v) = v.tax.netCents ∧
    supplement (consumer p v) = if specified p.item then v.tax.netCents else 0 := by
  have h : broad (origin p.seller.site) := by cases p.seller.site <;> rfl
  simp only [documented,Bool.and_eq_true,beq_iff_eq] at ok
  have e : eligible (consumer p v) := by simp [eligible,consumer,h]; grind
  have g : net (consumer p v) = general (consumer p v) := by
    have k := ok.2
    simp only [reconciled,Bool.and_eq_true,beq_iff_eq] at k
    exact k.2
  have u : actual (consumer p v) = net (consumer p v) := by
    unfold actual; rw [e]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,←g]
    split <;> simp [consumer]
  have z : net (consumer p v) = v.tax.netCents := by simp [net,consumer]; grind
  refine ⟨by grind,by grind,u.trans z,?_⟩
  rw [supplement,u,z]; rfl

structure Connected where
  query : Joint
  purchase : Paid
  deriving Repr,FromJson,ToJson

def entered (x : Connected) (d : Retail.Duty) : Joint :=
  {x.query with sales := {x.query.sales with charges := consumer x.purchase d :: x.query.sales.charges}}

structure Account where
  collection : Retail.Duty
  income : Return
  deriving Repr,ToJson

def connect (x : Connected) : Except String Account :=
  match Retail.calculate x.purchase.seller with
  | .error msg => .error msg
  | .ok d =>
    if documented x.purchase d then
      (joint (entered x d)).map (fun r => ⟨d,r⟩)
    else .error "Match actual 2025 payment to the computed California sales or discharged use tax"

theorem sales_to_income (x : Connected) (a : Account) (h : connect x = .ok a) :
    Retail.calculate x.purchase.seller = .ok a.collection ∧
    joint (entered x a.collection) = .ok a.income ∧
    documented x.purchase a.collection ∧
    x.purchase.id ∉ x.query.sales.charges.map Charge.id ∧
    line7 (entered x a.collection).sales.charges = line7 x.query.sales.charges +
      (if specified x.purchase.item then a.collection.tax.netCents else 0) := by
  unfold connect at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i d eq yes
  cases r : joint (entered x d) with
  | error _ => simp [r,Except.map] at h
  | ok v =>
    simp [r,Except.map] at h; cases h
    obtain ⟨_,_,_,_,_,w,_⟩ := results _ _ r
    have n := (traceable _ _ w).2.2.2.2
    simp only [entered,List.map_cons,List.nodup_cons,consumer] at n
    refine ⟨eq,r,yes,n.1,?_⟩
    change supplement (consumer x.purchase d) + _ = _ + _
    rw [(payment_only _ _ yes).2.2.2, Nat.add_comm]
    rfl
end TaxLaw.OptionalSales
