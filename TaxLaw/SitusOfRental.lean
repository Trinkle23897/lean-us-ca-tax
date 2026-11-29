import TaxLaw.VeteranRepayment
namespace TaxLaw.GoodsLaw
open Lean
open Leases
def LeaseCharacter (c : Contract) : Form → Prop
 | .saleFromInception => c.titleAtCompletionOrNominalOption ∧ (c.fixedTerm ∨ c.stateOrLocalBodySubjectToAppropriations)
 | .shortPrivilege => ¬security c ∧ c.onlyAtGrantorsPremisesOrBusiness ∧
                  c.durationMinutes < 24*60 ∧ c.chargesCentsForOneAgreement.sum < 20*100
 | .lease => ¬security c ∧ (¬c.onlyAtGrantorsPremisesOrBusiness ∨
              24*60 ≤ c.durationMinutes ∨ 20*100 ≤ c.chargesCentsForOneAgreement.sum)
theorem nature_of_lease (c : Contract) (k : Form) :
    some (classify c) = some k ↔ LeaseCharacter c k := by
   cases k <;> unfold classify security shortUse LeaseCharacter <;> grind [security]
theorem possession_here (p : Period) (v : Bool) :
    some (continuing p) = some v ↔ Identifies (p.propertyHere ∧ p.possessionByLesseeOrDesignee ∧ p.duringTerm) v :=
    answers _ _ _ (by unfold continuing;grind)
structure UseRent where
   propertySituatedInState : Bool
   rentRequiredInUseMeasure : Bool
   deriving Repr,ToJson,FromJson
def omitRent (x : UseRent) := rentalSalesExclusion x.propertySituatedInState x.rentRequiredInUseMeasure
theorem exempt_sales_rent (p : UseRent) (v : Bool) :
    some (omitRent p) = some v ↔ Identifies (p.rentRequiredInUseMeasure ∨ ¬p.propertySituatedInState) v :=
    answers _ _ _ (by unfold omitRent rentalSalesExclusion;grind)
structure Vehicle where
    qualifying415 : Bool
    qualifying670 : Bool
    deriving Repr,ToJson,FromJson
def fromVehicleCode (x : Vehicle) := (x.qualifying670,x.qualifying415)
theorem imported_vehicle (x : Vehicle) (v : Bool × Bool) :
    some (fromVehicleCode x) = some v ↔ (v.1 ↔ x.qualifying670) ∧ (v.2 ↔ x.qualifying415) := by
  cases v;unfold fromVehicleCode;grind
def ShortHaul (x : Truck) := x.registrableMotorTruck ∧ x.manufacturerWeightPounds ≤ 24000 ∧
     x.principallyRentalBusinessOneWayOrLocalIndividualPersonalProperty ∧ x.days ≤ 31 ∧ x.identifiedAsRequiredByBoard
theorem qualifies_truck (x : Truck) : oneWay x ↔ ShortHaul x := by simp [oneWay,ShortHaul,and_assoc]
def truckNotice (x : Truck) := (oneWay x,oneWay x && x.leasedToCustomer)
theorem tell_customer_designation_and_taxes (x : Truck) (v : Bool × Bool) :
    some (truckNotice x) = some v ↔ (v.1 ↔ ShortHaul x) ∧ (v.2 ↔ ShortHaul x ∧ x.leasedToCustomer) := by
   cases v;unfold truckNotice;rw [←qualifies_truck];grind
def Transporting (x : TransportEquipment) :=
   x ≠ .passengerVehicle465 ∧ x ≠ .passengerTrailerOrBaggage ∧
      ¬∃ t, x = .truck t ∧ ShortHaul t
theorem transport_category_or_component (x : TransportEquipment) (v : Bool) :
    some (mobile x) = some v ↔ Identifies (Transporting x) v := by
    apply answers;cases x <;> simp [mobile,Transporting,←qualifies_truck]
end TaxLaw.GoodsLaw
