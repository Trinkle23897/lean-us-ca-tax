import TaxLaw.AgencyAndProviderDuties
import TaxLaw.Diesel
namespace TaxLaw.RetailTransactionsLaw
open Lean
/-! One established price under §§6011–12. Deliveries and processing are
classified under reg. 1533.2. Apply the rule separately to each uniform lot. -/
inductive DieselPurpose where
 | farm263A | deliverFarmProduct | qualifyingFoodProcessing
 | deliverFinishedProcessedFood | other
 deriving Repr, DecidableEq, FromJson, ToJson

def qualifies : DieselPurpose → Bool
 | .farm263A | .deliverFarmProduct | .qualifyingFoodProcessing => true
 | _ => false

structure DieselLot where
 date : California.Date
 place : California.Sales.Location
 priceCents : Nat
 retailOrUseInCaliforniaOf60022Diesel : Bool
 salesTaxSide : Bool
 purpose : DieselPurpose
 agriculturalProof : Bool
 facts : SalesAct.DieselUse
 deriving Repr, ToJson, FromJson

def agriculturalRelief (x : DieselLot) :=
  x.retailOrUseInCaliforniaOf60022Diesel && qualifies x.purpose && x.agriculturalProof

def invoicedFuel (x : DieselLot) : SalesAct.Fuel :=
  ⟨x.date,x.place,x.priceCents,agriculturalRelief x,x.facts⟩

def dieselAccount (x : DieselLot) : Option SalesAct.FuelBill :=
  if x.retailOrUseInCaliforniaOf60022Diesel then (SalesAct.fuel (invoicedFuel x)).toOption else none

theorem agricultural_rates (x : DieselLot) (b : SalesAct.FuelBill) :
    dieselAccount x = some b ↔
     (x.retailOrUseInCaliforniaOf60022Diesel ∧
       ∃ r, California.Sales.locationRate x.date x.place = some r ∧
         (x.facts.boughtWithoutSurTaxOnWrittenCertification → SalesAct.exemptDiesel x.facts) ∧
         (agriculturalRelief x → ¬x.facts.laterTaxable60050) ∧
         b = SalesAct.fuelBill (invoicedFuel x) (r-California.Sales.statewide)) := by
  by_cases bad :
     (x.facts.boughtWithoutSurTaxOnWrittenCertification = true ∧ SalesAct.exemptDiesel x.facts = false) ∨
     (agriculturalRelief x = true ∧ x.facts.laterTaxable60050 = true)
  all_goals
    cases loc : California.Sales.locationRate x.date x.place <;>
      simp [dieselAccount,invoicedFuel,SalesAct.fuel,loc,bad,throw,throwThe,MonadExceptOf.throw,
        pure,Except.pure,Bind.bind,Except.bind,Except.toOption] <;> grind

theorem farm_retains_local_tax (x : DieselLot) (b : SalesAct.FuelBill)
    (ok : dieselAccount x = some b) (relief : agriculturalRelief x) :
    b.totalPPM = 22500 + b.districtPPM := by
  obtain ⟨_,r,_,_,_,rfl⟩ := (agricultural_rates x b).mp ok
  simp [SalesAct.fuelBill,invoicedFuel,relief]

def excusedDiesel (x : DieselLot) := agriculturalRelief x || SalesAct.exemptDiesel x.facts

/-- Allocation of net receipts after refunds on the Board's quarterly
estimate with Finance concurrence. Rail receives 1/8 of the (b) increase. -/
structure DieselIncrement where
 chargePPM : Nat
 publicTransit99312point1 : Nat
 rail99312point3 : Nat
 deriving Repr, ToJson, DecidableEq

def postSB1 (sale : Bool) (x : DieselLot) :=
 x.retailOrUseInCaliforniaOf60022Diesel && x.salesTaxSide == sale &&
 x.date.valid && x.date.stamp ≥ 20170428

def publicShares (x : DieselLot) : DieselIncrement :=
 if x.date.stamp < 20171101 then ⟨17500,17500,0⟩ else ⟨57500,52500,5000⟩

def increment (sale : Bool) (x : DieselLot) : Option DieselIncrement :=
 if postSB1 sale x then some (if excusedDiesel x then ⟨0,0,0⟩ else publicShares x) else none

theorem supplemental_rate (sale : Bool) (x : DieselLot) (v : Option DieselIncrement) :
    some (increment sale x) = some v ↔
      ((postSB1 sale x ∧ ¬excusedDiesel x ∧
        v = some (if x.date.stamp < 20171101 then ⟨17500,17500,0⟩
           else ⟨17500+40000,17500+40000-40000/8,40000/8⟩)) ∨
       (postSB1 sale x ∧ excusedDiesel x ∧ v = some ⟨0,0,0⟩) ∨
       (¬postSB1 sale x ∧ v = none)) := by
  simp [increment,publicShares]; grind

structure CertifiedDiesel where
 supplementalExemption : Bool
 purchaserAsRetailerWithInterestAtTaxableUse : Bool
 deemedReceiptsCents : Nat
 deriving Repr, ToJson, DecidableEq

def since2011 (x : DieselLot) :=
 x.retailOrUseInCaliforniaOf60022Diesel && x.date.valid && x.date.stamp ≥ 20110701

def certificateEffect (x : DieselLot) : CertifiedDiesel :=
 let back := since2011 x && SalesAct.collectLater x.facts
 ⟨since2011 x && SalesAct.exemptDiesel x.facts,back,if back then x.priceCents else 0⟩

theorem certified_use_and_change (x : DieselLot) (v : CertifiedDiesel) :
 some (certificateEffect x) = some v ↔
   (v.supplementalExemption ↔ since2011 x ∧ x.facts.suppliedCompleteCertificate ∧
     ((x.facts.exemptPart31 ∧ ¬x.facts.backup60058 ∧ ¬x.facts.payment60108) ∨ x.facts.payment60502_2)) ∧
   (v.purchaserAsRetailerWithInterestAtTaxableUse ↔ since2011 x ∧
     x.facts.boughtWithoutSurTaxOnWrittenCertification ∧ x.facts.laterTaxable60050) ∧
   v.deemedReceiptsCents = (if v.purchaserAsRetailerWithInterestAtTaxableUse then x.priceCents else 0) := by
   cases v
   simp [certificateEffect,SalesAct.exemptDiesel,SalesAct.collectLater]
   grind

def cropDiesel (sale : Bool) (use : DieselPurpose) : DieselLot :=
 ⟨⟨2025,8,1⟩,.verifiedAllIn 97500,100000,true,sale,use,true,(SalesAct.pump false false false).use⟩

def reimbursedDiesel : DieselLot :=
 {cropDiesel true .other with facts := (SalesAct.pump false true true).use}
end TaxLaw.RetailTransactionsLaw
