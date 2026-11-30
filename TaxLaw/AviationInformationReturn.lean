import TaxLaw.ShopReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants
deriving instance Repr, FromJson, ToJson for AircraftReport

inductive DataDuty where
  | outside
  | quarterlyAdditionalReturn (due : Date) (withRemittance replacesRegular : Bool)
      (stateAndDistrictRevenueDisclosure : Bool) (failurePenaltyDollars : Nat)
  | accuracyPenaltyDollars (amount : Nat)
  deriving Repr, ToJson, DecidableEq

def aviationRule (k : String) (q : AircraftReport) : Option (Resolution DataDuty) :=
  if !q.inQuarter.valid then none else
  if k="6452.05" then
    let post := DataDuty.quarterlyAdditionalReturn (quarterDue q.inQuarter) false false true
    some ⟨needsJet q,q.reportOrDataFailure,.outside,post 0,post 5000⟩
  else if k="6591.3" then
    some ⟨needsJet q,q.penalty6452_05Imposed,.outside,
      .accuracyPenaltyDollars (accuracyAmount q),.accuracyPenaltyDollars 0⟩
  else none

theorem accuracy_iff (q : AircraftReport) :
    resolve (aviationRule "6591.3") q=some (.accuracyPenaltyDollars 5000) ↔
    q.inQuarter.valid ∧ q.inQuarter.year≥2020 ∧ q.jetFuelRetailer ∧
      q.inaccurateAndSubstantiallyInconsistent ∧ q.penalty6452_05Imposed=false := by
  simp [resolve,aviationRule,Resolution.result,needsJet,accuracyAmount];grind

def jetQuarter (untimelyCharged : Bool) : AircraftReport :=
  ⟨⟨2025,1,31⟩,true,untimelyCharged,true,untimelyCharged⟩

theorem fuel_information (k : String) (x : Merchants.AircraftReport) (v : DataDuty) :
    resolve (aviationRule k) x=some v ↔ permits (aviationRule k) x v :=
  prescribed_effect (aviationRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
