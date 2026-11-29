import TaxLaw.ChargedOffGoods
namespace TaxLaw.GoodsLaw
open Lean
open SalesAct (Variant)
deriving instance Repr,ToJson,FromJson for SalesAct.Referral, SalesAct.Collection, SalesAct.Error
deriving instance Repr,DecidableEq,ToJson for PurchaseTax.Directive
def competent (v : Variant) (x : SalesAct.Collection) :=
      x.date.valid && x.finalJudicialTrigger.all California.Date.valid && SalesAct.variant x == some v
def underVersion (v : Variant) (x : SalesAct.Collection) :=
   if competent v x then some (PurchaseTax.details x v) else none
def Collects (v : Variant) (x : SalesAct.Collection) :=
    x.soldForUseHere ∧ SalesAct.engaged x v ∧ ¬x.applicable6292or6293OrExemption
def Demanded (k : Variant) (q : SalesAct.Collection) (x : PurchaseTax.Directive) :=
   competent k q ∧ ¬x.civilProcessJurisdictionLimited ∧
    (x.limitedToParts1And1_5 ↔ k = .original ∧ SalesAct.mailOnly q) ∧
    (if x.prescribedReceipt then Collects k q ∧
      x.reason = (if q.taxableLease then .leasePayment else if q.taxableOnlyLater then .taxableUse else .sale)
       else ¬Collects k q ∧ x.reason = .noDutyHere)
theorem in_operative_edition (k : Variant) (q : SalesAct.Collection) (r : PurchaseTax.Directive) :
    underVersion k q = some r ↔ Demanded k q r := by
    have ⟨a,b,c,d⟩ := PurchaseTax.timing q k
    cases r; simp [underVersion,Demanded,PurchaseTax.details,Collects];grind
theorem other_versions_deferred (k a : Variant) (q : SalesAct.Collection)
    (different : a ≠ k) (v : PurchaseTax.Directive) (h : underVersion k q = some v) :
    underVersion a q = none := by simp [underVersion,competent] at *;grind
structure Defect where
   newRegistrant6203c4AndNotPreviouslyRequired : Bool
   omittedDueCollectionAndRemittance : Bool
   circumstances : SalesAct.Error
   deriving Repr,ToJson,FromJson
def discretion (x : Defect) :=
   let p := x.circumstances
   x.newRegistrant6203c4AndNotPreviouslyRequired && x.omittedDueCollectionAndRemittance &&
      p.newEconomicRegistrationNotPreviouslyRequired.valid && p.firstPeriodDay.valid &&
      p.lastPeriodDay.valid && p.firstPeriodDay.stamp ≤ p.lastPeriodDay.stamp && SalesAct.eligibleForRelief p
theorem may_relieve_penalties_and_interest (x : Defect) (v : Bool) :
   some (discretion x) = some v ↔
    let p := x.circumstances
    Identifies (x.newRegistrant6203c4AndNotPreviouslyRequired ∧ x.omittedDueCollectionAndRemittance ∧
        p.newEconomicRegistrationNotPreviouslyRequired.valid ∧ p.firstPeriodDay.valid ∧ p.lastPeriodDay.valid ∧
        p.firstPeriodDay.stamp ≤ p.lastPeriodDay.stamp ∧
        20190401 ≤ p.newEconomicRegistrationNotPreviouslyRequired.stamp ∧
        p.goodFaithNoNeglectMeetsAgencyRequirements ∧ p.relatedAndOwnLast12Cents ≤ 100000000 ∧
        ¬p.facilitator ∧ 20190401 ≤ p.firstPeriodDay.stamp ∧ p.lastPeriodDay.stamp ≤ 20221231) v := by
    apply answers;simp [discretion,SalesAct.eligibleForRelief,and_assoc]
end TaxLaw.GoodsLaw
