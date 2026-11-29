import TaxLaw.CarrierReturns
import TaxLaw.Collection
import TaxLaw.Refunds
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

def adopt {α β : Type} (p : Procedure.Rule α β) :=
  checked p.trigger p.exception p.ordinary p.special (Procedure.branch p) (fun _ _ => rfl)

def origin (year : Nat) (marine : Bool) : Date :=
  if marine then ⟨year+1,6,15⟩ else ⟨year+1,4,1⟩
-- No deadline supplied by this rule for fraud with a return or a §12430/12431 notice.
def statutoryLimit (year : Nat) (marine : Bool) (filed : Option Date) (fraud order : Bool) :=
  let start := origin year marine
  if order then none else match filed with
    | none => some (Procedure.months start 96)
    | some d => if fraud then none else some (Procedure.months (Procedure.later start d) 48)

def noticeLimit : Article "CA:12432" :=
  ⟨direct (fun _ => true) (fun p : Nat × Bool × Option Date × Bool × Bool =>
      statutoryLimit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)⟩
def timelyWaivers : Article "CA:12433" := ⟨adopt (Procedure.writtenWaiver "12432")⟩
def serviceOn (sealedPaidRecordAddressUSPS deliveredPersonallyToProperParty : Bool) (day : Nat) :=
  if sealedPaidRecordAddressUSPS || deliveredPersonallyToProperParty then some day else none
def dateServed : Article "CA:12434" :=
  ⟨direct (fun _ => true) (fun p : Bool × Bool × Nat => serviceOn p.1 p.2.1 p.2.2)⟩

structure ReviewCase where
  proposed : Exam
  marine : Bool
  actualFiled : Option Date
  fraudAnyPortion : Bool
  negligentOrIntentionalDisregardWithoutFraudOnAPortion : Bool
  grant12636OnEstimated : Bool
  extensionsInOrderAgreedAndEndExclusive : List (Date × Date)
  noticeMailedOrDelivered : Date
  mailCompliant : Bool
  personalService : Bool
  filedDaysAfter : Option Nat
  validWrittenPetitionWithGroundsCorrectionAndCopy : Bool
  requestedOralAtFiling : Bool
  hearingNoticeDays : Nat
  assertedIncreaseByHearing : Bool
  revisedBeforeFinal : Option Nat
  decisionServiceDaysAfter : Option Nat
  serviceStandingReliefAndNoTollingChecked : Bool
  deriving Repr, ToJson, FromJson

def expires (x : ReviewCase) :=
  (statutoryLimit 2025 x.marine x.actualFiled x.fraudAnyPortion false).map (fun last =>
    x.extensionsInOrderAgreedAndEndExclusive.foldl (fun n r =>
      Procedure.extendPeriod n ⟨true,Home.ordinal r.1,Home.ordinal r.2⟩) (Home.ordinal last+1))
def served (x : ReviewCase) := (serviceOn x.mailCompliant x.personalService
  (Home.ordinal x.noticeMailedOrDelivered)).any (fun day => !(expires x).any (· ≤ day))
def petitioned (x : ReviewCase) :=
  x.validWrittenPetitionWithGroundsCorrectionAndCopy && x.filedDaysAfter.any (· ≤ 30)
def increaseOK (original proposed : Nat) (claimed noLongerOpen : Bool) :=
  !noLongerOpen && (proposed ≤ original || claimed)
def newAmount (p : Nat) (x : ReviewCase) :=
  let a := x.revisedBeforeFinal.getD p
  if increaseOK p a x.assertedIncreaseByHearing false then a else p
def dueOffset (x : ReviewCase) :=
  if petitioned x then x.decisionServiceDaysAfter.map (·+30) else some 30
def petitionInTime : Article "CA:12428" := ⟨direct served (fun p => (petitioned p,dueOffset p))⟩
def requireHearing : Article "CA:12429" :=
  ⟨direct petitioned (fun p => ("reconsider",p.requestedOralAtFiling,20,"notice of time and place to both; continuance permitted"))⟩
def revisionAuthority : Article "CA:12430" := ⟨direct (fun _ => true)
  (fun p : Nat × Nat × Bool × Bool => increaseOK p.1 p.2.1 p.2.2.1 p.2.2.2)⟩
def finalDecision : Article "CA:12431" := ⟨direct petitioned dueOffset⟩

def noReturnCents (amount : Nat) (x : ReviewCase) :=
  if !x.proposed.filedReturn && !x.grant12636OnEstimated then tenth amount else 0
def neglectCents (amount : Nat) (x : ReviewCase) :=
  if x.proposed.filedReturn && x.negligentOrIntentionalDisregardWithoutFraudOnAPortion then tenth amount else 0
def fraudCents (amount : Nat) (x : ReviewCase) :=
  if x.fraudAnyPortion then (amount+2)/4 else 0
def penaltyBy (f : Nat → ReviewCase → Nat) := direct (fun p : Nat × ReviewCase => mustAssess p.2.proposed)
  (fun p => f p.1 p.2)
def estimatedPenalty : Article "CA:12633" := ⟨penaltyBy noReturnCents⟩
def neglectPenalty : Article "CA:12634" := ⟨penaltyBy neglectCents⟩
def fraudPenalty : Article "CA:12635" := ⟨penaltyBy fraudCents⟩

theorem estimated_or_reported (amount : Nat) (p : ReviewCase) :
    noReturnCents amount p = 0 ∨ neglectCents amount p = 0 := by
  by_cases h : p.proposed.filedReturn = true <;> simp [noReturnCents,neglectCents,h]
theorem neither_increase_nor_wait (p : ReviewCase) (r : Nat)
    (noClaim : p.assertedIncreaseByHearing = false) (late : p.filedDaysAfter = some 31) :
    newAmount r p ≤ r ∧ dueOffset p = some 30 := by
  simp [newAmount,increaseOK,noClaim,petitioned,dueOffset,late]; grind

end TaxLaw.Insurers
