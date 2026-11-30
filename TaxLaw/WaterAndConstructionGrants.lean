import TaxLaw.InternationalTransport
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open NonDomestic (Fixture Historic oldConstruction)
deriving instance Repr,ToJson,FromJson for Historic,Fixture

structure ThriftReceipt where
    domesticBuildingLoanUnder7701a19 : Bool
    assistanceFSLICunder406f : Bool
    exchangedNoteOrInstrument : Bool
    received : Date
    yearEnd : Date
    pursuantToAcquisitionOrMerger : Option Date
    value : Nat
    deriving Repr,ToJson,FromJson

def eligibleThrift (p : ThriftReceipt) :=
   p.domesticBuildingLoanUnder7701a19 ∧ p.assistanceFSLICunder406f ∧
    (p.received.year≤1988 ∨ p.yearEnd.year≤1988 ∨
      ∃ d,p.pursuantToAcquisitionOrMerger=some d ∧ d.year≤1988)

def thriftDates (x : ThriftReceipt) :=
   x.received.valid && x.yearEnd.valid && x.received.stamp≤x.yearEnd.stamp &&
     x.pursuantToAcquisitionOrMerger.all Date.valid

/-- Exclusion, protection against a basis reduction, and
    protection against §24425 disallowance for the exempt receipt. -/
def thriftTreatment (x : ThriftReceipt) : Option (Nat × Bool × Bool) :=
    if !thriftDates x then none else
    let covered := x.domesticBuildingLoanUnder7701a19 && x.assistanceFSLICunder406f &&
        (!(x.received.year>1988 && x.yearEnd.year>1988) ||
          x.pursuantToAcquisitionOrMerger.any (fun d => d.year<1989))
    some (if covered then x.value else 0,covered,covered)

theorem protected_old_merger (x : ThriftReceipt) (v : Nat × Bool × Bool) :
    thriftTreatment x=some v ↔ thriftDates x ∧
     ((eligibleThrift x ∧ v=(x.value,true,true)) ∨
      (¬eligibleThrift x ∧ v=(0,false,false))) := by
   cases h : x.pursuantToAcquisitionOrMerger <;> simp [thriftTreatment,eligibleThrift,h] <;> grind

def refundOfSupplierPrice (x : Fixture) :=
  if x.waterSupplierRebateForCostOfPurchaseOrInstallation &&
     Recovery.waterDevice (.closet x.meetsA112_19_2 x.milliGallonsPerFlush)
  then some x.amount else none

theorem water_closet_limit (x : Fixture) (v : Option Nat) :
    some (refundOfSupplierPrice x)=some v ↔
      v=(if x.waterSupplierRebateForCostOfPurchaseOrInstallation ∧ x.milliGallonsPerFlush≤1600 ∧
          x.meetsA112_19_2 then some x.amount else none) := by
  simp [refundOfSupplierPrice,Recovery.waterDevice];grind

structure ConstructionAid where
    historic : Historic
    customerConnectionOrStartStop : Bool
    federalRecoveryUnder87_09_026 : Bool
    otherwiseCapital : Bool
    deriving Repr,ToJson,FromJson

def aided (x : ConstructionAid) :=
   {x.historic with qualifyingNonConnectionAid := !x.customerConnectionOrStartStop &&
          (x.historic.qualifyingNonConnectionAid || x.federalRecoveryUnder87_09_026)}

def oldTreatment (x : ConstructionAid) : Option (Nat × Bool) :=
   if x.historic.year<1977 || x.historic.year≥1992 || x.historic.qualifyingUseBP>10000 then none else
   let special := oldConstruction (aided x)
   some (if x.otherwiseCapital || special then x.historic.amount else 0,special)

def aidedWork (x : ConstructionAid) :=
   let h := x.historic
   h.requiredPublicUtility ∧ h.notInRateBase ∧ ¬x.customerConnectionOrStartStop ∧
   (h.qualifyingNonConnectionAid ∨ x.federalRecoveryUnder87_09_026) ∧
   (h.propertyAlreadyQualifiedFacility ∨ (h.amount≤h.timelyDocumentedMotivating1231Spending ∧
      8000≤h.qualifyingUseBP))

theorem historical_zero_basis_and_bar (x : ConstructionAid) (v : Nat × Bool) :
    oldTreatment x=some v ↔ 1977≤x.historic.year ∧ x.historic.year<1992 ∧
    x.historic.qualifyingUseBP≤10000 ∧ (v.2 ↔ aidedWork x) ∧
    v.1=(if x.otherwiseCapital ∨ v.2 then x.historic.amount else 0) := by
  obtain ⟨n,b⟩ := v
  simp [oldTreatment]
  rw [Bool.eq_iff_iff (b:=b)]
  simp [oldConstruction,aided,aidedWork];grind

def thrift (acquisition : Nat) : ThriftReceipt :=
   ⟨true,true,true,⟨1989,12,31⟩,⟨1989,12,31⟩,some ⟨acquisition,12,31⟩,800⟩

def historicRecovery (bp : Nat) : ConstructionAid :=
   ⟨⟨1991,true,false,true,false,1000,bp,1000⟩,false,true,false⟩
end TaxLaw.CompanyGroupLaw
