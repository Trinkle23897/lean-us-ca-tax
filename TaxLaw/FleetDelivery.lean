import TaxLaw.CrossStateExempt
namespace TaxLaw.Shops
open Lean SourceReading
inductive Fleet where | truck | truckTractor | trailerOrSemi | coach | dolly
  deriving DecidableEq, Repr, ToJson, FromJson
structure ExportTruck where
  kind : Fleet
  usedNotRemanufactured : Bool
  unladenPounds : Nat
  delivered : Date
  movedOut : Date
  madeHere : Bool
  deliveredHereManufacturerOrDealer : Bool
  movedFromLocalManufacturerAfterDeliveryThere : Bool
  nonresidentOutsideDealerOutsideUseWithAffidavit : Bool
  evidenceOutsideRegistration : Bool
  evidenceOutsideLicense : Bool
  permanentTrailerPlate : Bool
  approvedInternationalRegistration : Bool
  evidenceDOTOrUnified : Bool
  exclusivelyInterstateOrForeign : Bool
  specifiedDealerAndExclusiveUseAffidavit : Bool
  timelyDepartureAffidavit : Bool
  deriving Repr, ToJson, FromJson
def outBy (n : Nat) (q : ExportTruck) :=
  q.delivered.valid && q.movedOut.valid && q.movedOut.stamp ≥ q.delivered.stamp &&
    civilDay q.movedOut ≤ civilDay q.delivered+n && q.timelyDepartureAffidavit
def atPlant (q : ExportTruck) :=
  !q.usedNotRemanufactured && (q.unladenPounds ≥ 6000 || q.kind == .coach || q.kind == .dolly) &&
    q.movedFromLocalManufacturerAfterDeliveryThere && q.nonresidentOutsideDealerOutsideUseWithAffidavit &&
    q.evidenceOutsideRegistration && outBy 30 q
def maximumDays (q : ExportTruck) := if q.madeHere then 75 else 30
def approvedExport (v : ExportTruck) (later : Bool) :=
  let compatible := if later then !v.usedNotRemanufactured && v.kind == .trailerOrSemi
                    else v.kind == .truck || v.kind == .trailerOrSemi
  let records := (v.evidenceOutsideLicense && v.evidenceOutsideRegistration) ||
    ((v.permanentTrailerPlate || (!later && v.approvedInternationalRegistration)) &&
       v.evidenceDOTOrUnified && v.exclusivelyInterstateOrForeign)
  compatible && v.deliveredHereManufacturerOrDealer && v.unladenPounds ≥ 6000 &&
     v.specifiedDealerAndExclusiveUseAffidavit && records && outBy (maximumDays v) v
def manufacturingSite : Article "CA:6388" := ⟨free atPlant⟩
def affidavit : Article "CA:6388.3" :=
  ⟨direct (fun n : String => n == "6388" || n == "6388.5") (fun _ => "prepare and distribute purchaser affidavit")⟩
def outUntil : Article "CA:6388.5" :=
  ⟨free (fun v => v.delivered.year < 2029 && approvedExport v false)⟩
def outAfter : Article "CA:6388.5" :=
  ⟨free (fun v => v.delivered.year ≥ 2029 && approvedExport v true)⟩
theorem changed_truck (v : ExportTruck) (u : v.usedNotRemanufactured) :
    approvedExport v true = false := by simp [approvedExport,u]
structure ExportFinding where
  lastDayFromDelivery : Date
  manufacturerExemption6388 : Bool
  section6388_5 : Bool
  wouldMeetNarrowerTest : Bool
  deriving DecidableEq, Repr, ToJson
def exportEligibility (x : ExportTruck) : Except String ExportFinding := do
  if !x.delivered.valid2025 || !x.movedOut.valid || x.movedOut.stamp < x.delivered.stamp ||
     (x.permanentTrailerPlate && x.kind != .trailerOrSemi) ||
     (x.movedFromLocalManufacturerAfterDeliveryThere && !x.deliveredHereManufacturerOrDealer) then
    throw "Check vehicle category, documented registration and actual delivery and departure."
  return ⟨California.Statute.plusDays (maximumDays x) x.delivered,atPlant x,approvedExport x false,approvedExport x true⟩
def outgoing (here : Bool) (days : Nat) : ExportTruck :=
  let d := California.Date.mk 2025 2 1
  ⟨.truck,true,6000,d,California.Statute.plusDays days d,here,true,false,false,
       false,false,false,true,true,true,true,true⟩
end TaxLaw.Shops
