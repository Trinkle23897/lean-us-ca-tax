import TaxLaw.TravelUse
namespace TaxLaw.Shops
open Lean SourceReading
def free {α : Type} (test : α → Bool) := direct test (fun _ => (0:Nat))
inductive Authority where
  | usOrUnincorporated | incorporated (whollyFederalDirectOrWhollyOwnedCorp : Bool)
  | americanRedCross | contractorRealtyInCalifornia | other
  deriving DecidableEq
def government : Authority → Bool
  | .usOrUnincorporated | .americanRedCross | .incorporated true => true
  | _ => false
def UnitedStates : Article "CA:6381" := ⟨free government⟩
def improvement : Article "CA:6384" :=
  ⟨direct (fun q : Authority × Nat => q.1 == .contractorRealtyInCalifornia) (fun q => q.2)⟩
def usPurchase : Article "CA:6402" :=
  ⟨free (fun q : Bool × Bool × Bool =>
      let (unincorporatedAgency,surplusReported,contractorInventory) := q
      unincorporatedAgency && !surplusReported && !contractorInventory)⟩
def outOfStateJob : Article "CA:6386" :=
  ⟨free (fun q : Bool × Bool × Bool =>
      let (sellerPermit,incorporatedIntoOutsideRealtyUnderContract,properWrittenProof) := q
      sellerPermit && incorporatedIntoOutsideRealtyUnderContract && properWrittenProof)⟩
def foreignPort : Article "CA:6387" :=
  ⟨free (fun q : Bool × Bool × Bool =>
       let (solelyOutside,qualifiedExportAgent,actuallyToPortOutsideContinentalUSBeforeUse) := q
       solelyOutside && qualifiedExportAgent && actuallyToPortOutsideContinentalUSBeforeUse)⟩
structure Outbound where
  requiredBySaleContract : Bool
  shippedOutsideInFact : Bool
  retailerTransportOrDeliveredToCarrierBrokerOrForwarder : Bool
  arrangedByBuyer : Bool
def interstate (v : Outbound) :=
  v.requiredBySaleContract && v.shippedOutsideInFact && v.retailerTransportOrDeliveredToCarrierBrokerOrForwarder
def removeFromState : Article "CA:6396" := ⟨free interstate⟩
theorem buyer_arrangements (v : Outbound) (a : Bool) :
    interstate {v with arrangedByBuyer := a} = interstate v := rfl
structure FixedLease where
  obligationAtFixedPriceBegan : Date
  partyHasUnconditionalRightToTerminateForPeriod : Bool
  lessorElectedTaxOnRent : Bool
def protectedPeriod (v : FixedLease) :=
  v.obligationAtFixedPriceBegan.valid && v.obligationAtFixedPriceBegan.stamp < 19650801 &&
    !v.partyHasUnconditionalRightToTerminateForPeriod
def lessorFixed : Article "CA:6391" := ⟨free (fun x => protectedPeriod x && !x.lessorElectedTaxOnRent)⟩
def lesseeFixed : Article "CA:6407" := ⟨free protectedPeriod⟩
def singleTrip : Article "CA:6410" :=
  ⟨free (fun q : Bool × Bool => q.1 && q.2)⟩
def railWork : Article "CA:6411" :=
  ⟨free (fun q : Bool × Bool × Bool =>
    let (flangedAndCarrierOrLessorInCommerce,outsideWork,componentOrRelatedLabor) := q
    flangedAndCarrierOrLessorInCommerce && outsideWork && componentOrRelatedLabor)⟩
def clearance : Article "CA:6422.1" :=
  ⟨direct (fun p : Bool × Bool × Bool => p.1)
    (fun (_,permitIssuedAsPrescribed,violatedBoardRules) =>
      (permitIssuedAsPrescribed && !violatedBoardRules,violatedBoardRules))⟩
end TaxLaw.Shops
