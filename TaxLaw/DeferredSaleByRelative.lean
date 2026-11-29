import TaxLaw.BootAndConsideration
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (LaterTransfer)
open California (Date)
/-- Suspended days up to disposition, only while the original
    §1031(f) clock still ran. Exclude overlapping days. -/
inductive Diminished where
 | putHeld | anotherCanBuy | shortOrOther | none
 deriving DecidableEq,Repr,FromJson,ToJson
def dayHeld (x : List (Diminished × Bool)) := x.any (fun a=>a.1 != .none && a.2)
theorem one_per_day (x : List (Diminished × Bool)) (v : Bool) :
 some (dayHeld x)=some v ↔ (v=true ↔ ∃ a∈x,a.1≠.none ∧ a.2) := by
 cases v <;>simp [dayHeld] <;>grind

/-- Independently validated number of *distinct* suspended days,
    exactly from the last transfer to sale or the end of the period. -/
structure TwoYears where
 related : Bool
 eitherDisposed : Bool
 firstDeathBeforeSale : Bool
 involuntaryAndNoThreat : Bool
 secretaryApproval : Bool
 deferred : Int
 disposedOn : Date
 lastTransfer : Date
 suspendedDays : Nat
 hadNonrecognition : Bool
 deriving Repr,FromJson,ToJson
def elapsed (q : TwoYears) :=
 civilDay q.disposedOn-civilDay q.lastTransfer
def lengthDays (q : TwoYears) :=
 civilDay (ISO.afterMonths q.lastTransfer 24) - civilDay q.lastTransfer
def stated (q : TwoYears) :=
 q.lastTransfer.valid && (ISO.afterMonths q.lastTransfer 24).valid &&
 q.disposedOn.valid &&
 q.lastTransfer.stamp≤q.disposedOn.stamp && q.suspendedDays≤elapsed q
def occurred (q : TwoYears) : LaterTransfer :=
 ⟨q.related,decide (elapsed q-q.suspendedDays<lengthDays q),q.eitherDisposed,
    q.firstDeathBeforeSale,q.involuntaryAndNoThreat,q.secretaryApproval,q.deferred,q.disposedOn⟩
def trace (q : TwoYears) :=
 if stated q then some (if q.hadNonrecognition then Disposition.accelerate (occurred q) else none) else none
def Reverses (q : TwoYears) :=
 q.hadNonrecognition ∧ q.related ∧ q.eitherDisposed ∧
 elapsed q<lengthDays q+q.suspendedDays ∧
 ¬q.firstDeathBeforeSale ∧ ¬q.involuntaryAndNoThreat ∧ ¬q.secretaryApproval
theorem gain_at_second_sale (q : TwoYears) (v : Option (Date × Int)) :
 trace q=some v ↔ stated q ∧
 (Reverses q → v=some (q.disposedOn,q.deferred)) ∧
 (¬Reverses q → v=none) := by
 have s:stated q → q.suspendedDays≤elapsed q:=by simp [stated]
 simp [trace,Reverses,Disposition.accelerate,Disposition.protectedTransfer,Disposition.early,occurred]
 grind
def secondYear (n : Nat) : TwoYears :=
 ⟨true,true,false,false,false,42000,⟨2025,4,3⟩,⟨2023,4,3⟩,n,true⟩
end TaxLaw.ExchangeGainLaw
