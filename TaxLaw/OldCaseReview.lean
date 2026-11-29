import TaxLaw.OldEstatePreview
namespace TaxLaw.Legacy
open Lean Succession
open California (Date)

structure ArbitrationResult where
  state : State
  exclusive : Bool
  lastDayBoard : Option Date
  size : Option Nat
  chosenByOutsideStates : Option Bool
  bindsForOtherPurposes : Bool
  deriving DecidableEq, ToJson, Repr
def trackDispute (x : Dispute) : Except String ArbitrationResult := do
  if !x.election.valid || !x.asOf.valid || x.asOf.stamp < x.election.stamp ||
     x.daysSinceLastReceipt > Home.ordinal x.asOf-Home.ordinal x.election ||
     !x.fullyConstituted.all (fun s => s.valid && s.stamp ≥ x.election.stamp && s.stamp ≤ x.asOf.stamp) ||
     !x.decided.all (fun d => d.valid && d.stamp ≤ x.asOf.stamp &&
        x.fullyConstituted.any (fun v => d.stamp ≥ v.stamp)) ||
     (x.fullyConstituted.isSome && (!accepted x || !(mustArbitrate x || x.compromiseReached))) then
    throw "Verify §13830 applies to this open death-tax dispute. Supply registered notices, actual elapsed time and ordered board dates."
  let needs := mustArbitrate x
  return ⟨progress x,soleProcedure x,x.fullyConstituted.map (fun d => later d 12),
          if needs then some 3 else none,if needs then some (x.caseLaw.otherClaimants > 1) else none,false⟩
def appeal (day : Nat) (ud := 60) : Dispute :=
  ⟨⟨true,2,true,false⟩,true,some ud,41,some day,⟨2024,2,1⟩,⟨2024,3,30⟩,false,true,none,none⟩
def vote (day : Nat) : Dispute :=
  {appeal 41 with fullyConstituted := some ⟨2024,5,2⟩, daysSinceLastReceipt := 400,
                  asOf := ⟨2025,5,7⟩, decided := some ⟨2025,5,day⟩}

structure AuditClaim where
  oldCaseVerified : Bool
  gst : Bool
  audit : Inquiry
  separateClaim : ClaimDate
  deriving Repr, ToJson, FromJson
structure Remedies where
  lastAssessment : Option Date
  additionalCents : Option Nat
  refundBy : Date
  confirmedRefundCents : Nat
  gstSuitBy : Option Date
  hasTimelySuit : Option Bool
  deriving Repr, ToJson, DecidableEq
def available (g : AuditClaim) : Except String Remedies := do
  let v := g.audit
  let z := g.separateClaim
  let dates := [v.dueTax,v.lastDayToFile,v.attempted,z.dueReturn,z.paid,z.overpaid,z.federalFinal]
  let others := [v.filed,v.writtenExtensionThrough,v.auditedGSTIncreaseFinal,z.application,z.determination,z.warrant,z.daySuit]
  if !g.oldCaseVerified || v.dueTax.year ≥ 2005 || !dates.all Date.valid ||
        !others.all (fun d => d.all Date.valid) then
    throw "Older event, verified applicability and dates, separate disputed amounts for assessment and refund."
  return ⟨if noLimit v then none else some (ordinaryLimit g.gst v),
          if timelyAssess g.gst v then some (v.controllerCents-v.returnCents) else none,
          refundLimit g.gst z,giveBack g.gst z,if g.gst then some (suitLimit z) else none,
          if g.gst then some (timelySuit z) else none⟩
def auditOld (skip := false) (fraud := false) : AuditClaim :=
  ⟨true,skip,⟨⟨2004,7,15⟩,⟨2005,4,15⟩,some ⟨2005,4,1⟩,fraud,none,
     if skip then some ⟨2010,4,15⟩ else none,⟨2010,4,16⟩,7000000,7500000⟩,
   ⟨⟨2005,4,15⟩,⟨2005,4,15⟩,⟨2005,4,15⟩,⟨2010,4,15⟩,some ⟨2010,4,16⟩,none,none,none,20000,true,true⟩⟩
end TaxLaw.Legacy
