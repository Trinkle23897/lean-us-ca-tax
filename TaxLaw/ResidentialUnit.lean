import TaxLaw.ManufacturedDwellings
namespace TaxLaw.GoodsLaw
open Lean
-- One mobilehome including integral installed items. No separate
-- accessories. Exact measures in 1/100 of the purchase-price unit.
inductive Installation where
   | foundation18551 | residence18613 | other
   deriving Repr,DecidableEq,FromJson,ToJson
structure UnitFacts where
   typeUnder18008Or18211 : Bool
   newHome : Bool
   initialQualifiedIfUsed : Option Installation
   soldByRetailerForResidentialOccupancy : Bool
   installedUnder : Installation
   subjectThereafterToPropertyTax : Bool
   manufacturer : Bool
   licensedDealer18002_6 : Bool
   otherwiseTaxableSale : Bool
   actualAcquisitionAmount : Nat
   comparableManufacturerPriceToRetailerConsumerHere : Nat
   toPurchaser : Nat
   writtenCertification : Bool
   otherUse : Bool
   otherUseIndependentlyExemptOrExcluded : Bool
   deriving Repr,ToJson,FromJson
def path (base : Bool) := if base then Installation.foundation18551 else .residence18613
def newOccupancy (base : Bool) (x : UnitFacts) := x.typeUnder18008Or18211 && x.newHome &&
   x.soldByRetailerForResidentialOccupancy && x.installedUnder == path base && x.subjectThereafterToPropertyTax
def usedAfter (base : Bool) (x : UnitFacts) :=
   x.typeUnder18008Or18211 && !x.newHome && x.initialQualifiedIfUsed == some (path base)
def acquired (x : UnitFacts) :=
    if x.manufacturer then x.comparableManufacturerPriceToRetailerConsumerHere else x.actualAcquisitionAmount
def recapture (x : UnitFacts) := x.writtenCertification && x.otherUse && !x.otherUseIndependentlyExemptOrExcluded
inductive HomeRule where
   | ordinaryReview | exemptUsed
   | reduced (measure buyerRecapture : Nat)
       (consumerByOrdinaryTest specialDealerReportWhenInstalled : Bool)
   deriving Repr,ToJson,DecidableEq
def residential (base : Bool) (x : UnitFacts) : Option HomeRule :=
    if usedAfter base x then some .exemptUsed
    else if !newOccupancy base x then some .ordinaryReview
    else
     let n := 75*acquired x
     if recapture x && n>100*x.toPurchaser then none else
     some (.reduced n (if recapture x then 100*x.toPurchaser-n else 0)
       (x.otherwiseTaxableSale && !x.manufacturer) (base && x.licensedDealer18002_6))
def FirstInstall (q : UnitFacts) (base : Bool) :=
    q.newHome ∧ q.typeUnder18008Or18211 ∧ q.subjectThereafterToPropertyTax ∧
        q.soldByRetailerForResidentialOccupancy ∧ q.installedUnder = path base
def QualifiedEarlier (q : UnitFacts) (base : Bool) :=
  q.typeUnder18008Or18211 ∧ ¬q.newHome ∧ q.initialQualifiedIfUsed = some (path base)
def MobileRules (f : Bool) (q : UnitFacts) : HomeRule → Prop
  | .ordinaryReview => ¬QualifiedEarlier q f ∧ ¬FirstInstall q f
  | .exemptUsed => QualifiedEarlier q f
  | .reduced n b first special => FirstInstall q f ∧ 4*n=3*(100*acquired q) ∧
    (if q.writtenCertification ∧ q.otherUse ∧ ¬q.otherUseIndependentlyExemptOrExcluded then n+b=100*q.toPurchaser else b=0) ∧
     Identifies (q.otherwiseTaxableSale ∧ ¬q.manufacturer) first ∧ Identifies (f ∧ q.licensedDealer18002_6) special
theorem proportional_mobile_tax (f : Bool) (x : UnitFacts) (v : HomeRule) :
   residential f x = some v ↔ MobileRules f x v := by
   have a : newOccupancy f x ↔ FirstInstall x f := by simp [newOccupancy,FirstInstall]; grind
   have b : usedAfter f x ↔ QualifiedEarlier x f := by simp [usedAfter,QualifiedEarlier,and_assoc]
   have c : ¬(newOccupancy f x ∧ usedAfter f x) := by rw [a,b]; grind [FirstInstall,QualifiedEarlier]
   cases v <;> simp [residential,MobileRules,Identifies,←a,←b,recapture] <;> grind (splits := 15)
-- A reduced new-home sale allows a resale certificate and triggers
-- reporting on the sale period. The special dealer sentence in §6012.8
-- identifies an installation period. Escalate if different.
structure Periods where
   salePeriod : Nat
   installedByDealerPeriod : Option Nat
   withinLicensedDealerProvision : Bool
   deriving Repr,ToJson,FromJson
def reportPeriod (base : Bool) (x : Periods) :=
    if base && x.withinLicensedDealerProvision &&
      x.installedByDealerPeriod.any (· != x.salePeriod) then none else some x.salePeriod
theorem check_installation (f : Bool) (q : Periods) (v : Nat) :
   reportPeriod f q = some v ↔ v=q.salePeriod ∧
    (f → q.withinLicensedDealerProvision → ∀ s, q.installedByDealerPeriod = some s → s=v) := by
    cases j : q.installedByDealerPeriod <;> simp [reportPeriod,j] <;> grind
end TaxLaw.GoodsLaw
