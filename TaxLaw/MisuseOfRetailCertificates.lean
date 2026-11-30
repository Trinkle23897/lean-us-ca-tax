import TaxLaw.TaxableRemainder
import TaxLaw.CarrierCargo
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Shops
deriving instance Repr,ToJson,FromJson for Movement, FuelCertificate

structure Deviation where
 writtenCertificationOfChapterExemption : Bool
 goodFaithSeller : Bool
 differentMannerOrPurpose : Bool
 useEvent : Movement
 purchaseCost : Nat
 deriving Repr,ToJson,FromJson

def contradictsAssurance (d : Deviation) :=
 d.differentMannerOrPurpose &&
    actualUse {d.useEvent with transportedForSoleUseOutsideOrIncorporatedAndSent:=false} false
def purchaserInstead (x : Deviation) : Option (Bool × Option (Nat × Nat)) :=
 if x.writtenCertificationOfChapterExemption && x.useEvent.day.valid
 then some (x.goodFaithSeller,if contradictsAssurance x then some (x.useEvent.day.stamp,x.purchaseCost) else none)
 else none

theorem certificate_and_misuse (x : Deviation) (r : Bool × Option (Nat × Nat)) :
 purchaserInstead x=some r ↔
 x.writtenCertificationOfChapterExemption ∧ x.useEvent.day.valid ∧ r.1=x.goodFaithSeller ∧
 ((x.differentMannerOrPurpose ∧
     (enhanced x.useEvent x.useEvent.qualifiedOffenseConvictionPurchaser ∨
      (¬x.useEvent.resaleOfTPPInOrdinaryBusiness ∧ x.useEvent.exerciseOwnerRightOrLesseePossession)) ∧
     r.2=some (x.useEvent.day.stamp,x.purchaseCost)) ∨
     (¬contradictsAssurance x ∧ r.2=none)) := by
 cases r
 simp [purchaserInstead,contradictsAssurance,actualUse,enhanced];grind

def certifiedThenExported (good : Bool) : Deviation :=
 ⟨true,good,true,⟨⟨2025,5,7⟩,false,false,true,true,false,false,none,none⟩,500000⟩

/-- Separate statutory liabilities of the purchaser and any knowing
certifier. Amounts under subdivisions (b) and (c) are not summed. -/
structure AssessedFuel where
 sellerRelieved : Bool
 purchaserUnremittedTax : Nat
 knowingCertifierTax : Nat
 penaltyCents : Nat
 misdemeanor7153 : Bool
 deriving Repr,ToJson,DecidableEq

def taxesForMissingRefund (q : FuelCertificate) :=
 if q.eligibleUseAndReceivedCreditOrRefund then 0 else q.taxOnExciseCents-q.coveredByRemittanceCents

def reportFraud (q : FuelCertificate) : AssessedFuel :=
 ⟨q.goodFaith,taxesForMissingRefund q,if q.knowsIneligibleAtPurchase then q.taxOnExciseCents else 0,
   extraCharge q,q.knowsIneligibleAtPurchase && q.toEvadePaymentToSeller⟩

def certifiedFuel (q : FuelCertificate) :=
 if q.validRefundCertificate then some (reportFraud q) else none

theorem refund_certificate (s : FuelCertificate) (v : AssessedFuel) :
 certifiedFuel s=some v ↔ s.validRefundCertificate ∧
  v.sellerRelieved=s.goodFaith ∧ v.purchaserUnremittedTax=taxesForMissingRefund s ∧
  v.knowingCertifierTax=(if s.knowsIneligibleAtPurchase then s.taxOnExciseCents else 0) ∧
  v.penaltyCents=(if s.knowsIneligibleAtPurchase ∧ (s.personalGainOrTaxAvoidance ∨ s.toEvadePaymentToSeller)
     then max ((s.taxOnExciseCents+5)/10) 50000 else 0) ∧
  (v.misdemeanor7153 ↔ s.knowsIneligibleAtPurchase ∧ s.toEvadePaymentToSeller) := by
 cases v
 simp [certifiedFuel,reportFraud,extraCharge,Nat.max_comm];grind

theorem remittance_cap (s : FuelCertificate) :
 taxesForMissingRefund s ≤ s.taxOnExciseCents ∧
 (s.eligibleUseAndReceivedCreditOrRefund ∨ s.coveredByRemittanceCents≥s.taxOnExciseCents →
       taxesForMissingRefund s=0) := by
 simp [taxesForMissingRefund];grind

def fuelDeclaration (knows : Bool) : FuelCertificate :=
 ⟨true,true,false,75000,10000,knows,false,knows⟩
end TaxLaw.SaleExemptionsLaw
