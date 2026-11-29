import TaxLaw.OffshoreCarrier
namespace TaxLaw.GoodsLaw
open Lean
inductive EventAtPort where
   | cargoOrPassenger | addOrRemoveContainer | fuelTransfer | dockingFeeCharged
   | panamaEntryTransitOnly | other
   deriving Repr,DecidableEq,ToJson,FromJson
structure PointAtSea where
   id : Nat
   outsideState : Bool
   conductAsCommonCarrier : Bool
   events : List EventAtPort
   deriving Repr,ToJson,FromJson
def stopThere (p : PointAtSea) :=
    p.outsideState && p.conductAsCommonCarrier && p.events.any (· != .other)
def firstPort : List PointAtSea → Option Nat
  | [] => none
  | z::zs => if stopThere z then some z.id else firstPort zs
def CountsAsPort (p : PointAtSea) :=
    p.outsideState ∧ p.conductAsCommonCarrier ∧ ∃ e ∈ p.events, e ≠ .other
def Earliest : List PointAtSea → Nat → Prop
   | [],_ => False
   | p::ps,n => (CountsAsPort p ∧ p.id = n) ∨ (¬CountsAsPort p ∧ Earliest ps n)
theorem earliest_destination (ps : List PointAtSea) (v : Option Nat) :
    some (firstPort ps) = some v ↔ ∀ n, v = some n ↔ Earliest ps n := by
   apply givesOption;intro n
   have a (z : PointAtSea) : stopThere z ↔ CountsAsPort z := by
       simp [stopThere,CountsAsPort,and_assoc]
   induction ps with
   | nil => simp [firstPort,Earliest]
   | cons t ts ih => cases b : stopThere t <;> simp [firstPort,Earliest,b,←a,ih]
structure WaterClaim where
   claiming : Bool
   sellerPermitRequired : Bool
   notifiedOfReturns : Bool
   owesForFuelWronglyClaimed : Bool
   recordRequest : Bool
   furnishedProofOfDestinationAndExemptQuantity : Bool
   deriving ToJson,FromJson,Repr
structure RequiredClaims where
   registerAndObtainNumberPartsAndSecurity6701 : Bool
   fileAsPrescribed : Bool
   recordsDue : Bool
   mayRevokeFuelNumber : Bool
   analystReportOfThreeSeaportIndicatorsBy : California.Date
   deriving ToJson,Repr,DecidableEq
def fuelRegistration (x : WaterClaim) : RequiredClaims :=
  let register := x.claiming && !x.sellerPermitRequired
  let called := x.recordRequest && x.claiming
  ⟨register,register && (x.notifiedOfReturns || x.owesForFuelWronglyClaimed),
    called,called && !x.furnishedProofOfDestinationAndExemptQuantity,⟨2026,1,1⟩⟩
theorem document_on_request (x : WaterClaim) (v : RequiredClaims) :
   some (fuelRegistration x) = some v ↔
    Identifies (x.claiming ∧ ¬x.sellerPermitRequired) v.registerAndObtainNumberPartsAndSecurity6701 ∧
    Identifies (v.registerAndObtainNumberPartsAndSecurity6701 ∧
                       (x.notifiedOfReturns ∨ x.owesForFuelWronglyClaimed)) v.fileAsPrescribed ∧
     Identifies (x.claiming ∧ x.recordRequest) v.recordsDue ∧
     Identifies (v.recordsDue ∧ ¬x.furnishedProofOfDestinationAndExemptQuantity) v.mayRevokeFuelNumber ∧
       v.analystReportOfThreeSeaportIndicatorsBy=⟨2026,1,1⟩ := by
    cases v; simp [fuelRegistration,Identifies];grind (splits:=12)
end TaxLaw.GoodsLaw
