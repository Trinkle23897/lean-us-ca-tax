import TaxLaw.RefundPeriod
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure
inductive ClockKind where
 | federalRefund | californiaIncome | californiaSales
 deriving Repr, ToJson, FromJson, DecidableEq

def clockKind (k : String) : Option ClockKind :=
 if k="US:6511" then some .federalRefund
 else if k="19316" then some .californiaIncome
 else if k="6902.4" then some .californiaSales else none

structure Days where
 first : Nat
 afterLast : Nat
 deriving Repr, ToJson, FromJson, DecidableEq

def Days.contains (w : Days) (d : Nat) := w.first≤d && d<w.afterLast

/-- Day ordinals, first included and last excluded. The claimant was alive
    and unable to manage financial affairs throughout the stated interval. -/
structure Incapacity where
 days : Days
 verifiedMedicallyDeterminable : Bool
 terminal : Bool
 expectedContinuousMonths : Nat
 actualContinuousMonths : Nat
 proofIRS : Bool
 proofFTB : Bool
 proofCDTFA : Bool
 deriving Repr, ToJson, FromJson

def qualifying (kind : ClockKind) (x : Incapacity) :=
  let evidence := match kind with
    | .federalRefund => x.proofIRS | .californiaIncome => x.proofFTB | .californiaSales => x.proofCDTFA
  let duration := if kind == .californiaIncome then x.expectedContinuousMonths
                  else max x.expectedContinuousMonths x.actualContinuousMonths
  impaired ⟨true,x.verifiedMedicallyDeterminable && evidence,x.terminal,duration,false,false⟩

structure History where
  coveredIndividual : Bool
  alreadyBarredWhenActTookEffect : Bool
  unable : List Incapacity
  spouseOrOtherAuthority : List Days
  deriving Repr, ToJson, FromJson

def History.usable (h : History) :=
  h.unable.all (fun i => i.days.first≤i.days.afterLast) &&
    h.spouseOrOtherAuthority.all (fun d => d.first≤d.afterLast)

def coveredDay (kind : ClockKind) (h : History) (day : Nat) :=
  h.coveredIndividual && !h.alreadyBarredWhenActTookEffect &&
  h.unable.any (fun i => qualifying kind i && i.days.contains day) &&
  !h.spouseOrOtherAuthority.any (·.contains day)

def paused (kind : ClockKind) (h : History) (w : Days) : List Nat :=
  (List.range' w.first (w.afterLast-w.first)).filter (coveredDay kind h)

theorem day_iff (kind : ClockKind) (h : History) (w : Days) (day : Nat) :
    day∈paused kind h w ↔ w.first≤day ∧ day<w.afterLast ∧ h.coveredIndividual ∧
    h.alreadyBarredWhenActTookEffect=false ∧
    (∃ i∈h.unable,qualifying kind i ∧ i.days.contains day) ∧
    (∀ a∈h.spouseOrOtherAuthority, ¬a.contains day) := by
  simp [paused,coveredDay,List.mem_range'_1,List.any_eq_true,List.any_eq_false]
  grind

theorem days_unique (kind : ClockKind) (h : History) (w : Days) :
    (paused kind h w).Nodup ∧ (paused kind h w).length≤w.afterLast-w.first := by
  unfold paused
  constructor
  · exact List.Pairwise.filter _ (List.nodup_range')
  · simpa using List.length_filter_le (coveredDay kind h) (List.range' w.first (w.afterLast-w.first))

def validProvision (kind : ClockKind) (id : String) :=
  match kind with
  | .federalRefund => ["6511(a)","6511(b)","6511(c)"].contains id
  | .californiaIncome => ["19306","19308","19311","19312","19313"].contains id
  | .californiaSales => id == "6902"

structure TollTest where
  provision : String
  elapsed : Days
  history : History
  deriving Repr, ToJson, FromJson

def disabilityTime (k : String) (x : TollTest) : Option (Resolution Nat) := do
  let kind ← clockKind k
  let w := x.elapsed
  guard (w.first≤w.afterLast && x.history.usable)
  return ⟨validProvision kind x.provision && x.history.coveredIndividual,
    x.history.alreadyBarredWhenActTookEffect,0,(paused kind x.history w).length,0⟩

def overlapHistory (offset expected : Nat) : History :=
  let record := Incapacity.mk ⟨offset,offset+5⟩ true false expected 12 true true true
  ⟨true,false,[record,{record with days:=⟨offset+2,offset+7⟩}],[⟨offset+3,offset+5⟩]⟩

def overlappingDays (period : String) (expected : Nat) : TollTest :=
 ⟨period,⟨101,110⟩,overlapHistory 102 expected⟩

theorem no_double_toll :
   paused .federalRefund (overlapHistory 102 12) ⟨101,110⟩ = [102,103,104,107,108] ∧
   resolve (disabilityTime "US:6511") (overlappingDays "6511(a)" 11)=some 5 ∧
   resolve (disabilityTime "6902.4") (overlappingDays "6902" 11)=some 5 ∧
   resolve (disabilityTime "19316") (overlappingDays "19306" 11)=some 0 ∧
   resolve (disabilityTime "19316") (overlappingDays "19306" 12)=some 5 :=
   by decide +kernel

theorem covered_tolling (k : String) (x : TollTest) (v : Nat) :
    resolve (disabilityTime k) x=some v ↔ permits (disabilityTime k) x v :=
  prescribed_effect (disabilityTime k) x v
end TaxLaw.ReturnsAndCollectionLaw
