import TaxLaw.ExciseClaimIntervals
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure EstateRequest where
  lifetimeDeficiency : Bool
  fiduciaryOfEstate : Bool
  fiduciaryOfTrust : Bool
  liableForPortionCents : Nat
  writtenInRequiredForm : Bool
  request : Date
  served : Option Date
  deriving Repr, ToJson, FromJson

def requesterQualified (q : EstateRequest) :=
  q.fiduciaryOfEstate || q.fiduciaryOfTrust || q.liableForPortionCents > 0
def expeditedNotice (q : EstateRequest) :=
  q.lifetimeDeficiency && q.writtenInRequiredForm && requesterQualified q && q.request.valid
def timelyService (q : EstateRequest) :=
  expeditedNotice q && q.served.any (fun s => s.valid && Procedure.withinMonths q.request 4 s)
def decedentRows (src : String) (q : EstateRequest) : Plan Effect :=
  let notice := expeditedNotice q
  let due := Procedure.months q.request 4
  ⟨src,[[
    clause notice False (.instruction "Serve the deficiency determination notice within four months."),
    clause notice False (.deadline due),
    clause (timelyService q) False (.instruction "Service within the nominal period."),
    clause (notice ∧ q.served.any (fun s => s.valid && due.stamp < s.stamp)) False
      (.instruction "Service after the nominal period."),
    clause (¬q.request.valid ∨ q.served.any (fun s => !s.valid || s.stamp < q.request.stamp)) False
      (.review "Verify the request, service date and any prior notice.")]]⟩

def liableRemainder (day : Nat) : EstateRequest :=
  ⟨true,false,false,1,true,⟨2025,1,7⟩,some ⟨2025,5,day⟩⟩
theorem one_cent_can_trigger_notice :
    timelyService (liableRemainder 7) ∧
    timelyService (liableRemainder 8) = false ∧
    expeditedNotice {liableRemainder 7 with liableForPortionCents := 0} = false :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
