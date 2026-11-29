import TaxLaw.OtherExchanges
import TaxLaw.ReadingGroup
namespace TaxLaw.ExchangeGainLaw
open Lean
open California (Date)
open Disposition (Timetable Findings Use Transition)
deriving instance Repr, ToJson, FromJson for Use, Findings, Transition

/-- A single deferred exchange with one specified replacement.
    A verified day means the written identification and receipt of
    substantially the same property satisfy §1.1031(k)-1. No relief
    extending ordinary periods. Unknown identification is different
    from a confirmed absence of an identification. -/
def dates (t : Timetable) :=
 t.relinquished.valid && t.received.valid && t.dueWithExtension.valid &&
 t.verifiedIdentification.all (fun d=>d.valid && d.stamp≥t.relinquished.stamp) &&
 t.relinquished.stamp≤t.received.stamp && t.relinquished.stamp≤t.dueWithExtension.stamp
def same (f : Findings) := if dates f.calendar then some (Disposition.qualifies f) else none
def EligibleExchange (f : Findings) :=
 let t:=f.calendar
 f.bothReal ∧ f.sameKind ∧ ¬f.crossesUSBorder ∧
 (f.oldUse=.productive ∨ f.oldUse=.investment) ∧ (f.newUse=.productive ∨ f.newUse=.investment) ∧
 ¬f.structureAvoids1031f ∧
 (civilDay t.received≤civilDay t.relinquished+45 ∨
    ∃ i,t.verifiedIdentification=some i ∧ civilDay i≤civilDay t.relinquished+45) ∧
 civilDay t.received≤civilDay t.relinquished+180 ∧ civilDay t.received≤civilDay t.dueWithExtension
theorem ordinary_deadlines (f : Findings) (b : Bool) :
 same f=some b ↔ dates f.calendar ∧ (b=true ↔ EligibleExchange f) := by
 have p:Disposition.qualifies f ↔ EligibleExchange f:=by
   simp only [Disposition.qualifies,Disposition.named,Disposition.proper,
       Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq,
       Disposition.two_limits,EligibleExchange]
   cases f.calendar.verifiedIdentification <;>simp [and_assoc]
 cases b <;>simp [same] <;>grind

/-- Dates are supplied as YYYYMMDD after determining the return's
    tax year. The old personal income limits have their own sunset. -/
def readDate (x : Nat) : Date := ⟨x/10000,(x%10000)/100,x%100⟩
def plausible (t : Transition) :=
 (readDate t.taxableStart).valid && (readDate t.oldTransfer).valid && (readDate t.newReceipt).valid &&
  t.taxableStart≤min t.oldTransfer t.newReceipt
def restricted (corp : Bool) (t : Transition) :=
 if plausible t then some (Disposition.realOnly corp t) else none
theorem restricted_from (corp : Bool) (t : Transition) (b : Bool) :
 restricted corp t=some b ↔ plausible t ∧
 (b=true ↔ t.oldTransfer>20190110 ∧ t.newReceipt>20190110 ∧
    (corp ∨ t.taxableStart≥20250101 ∨ t.agiInStartingYear≥(if t.jointHeadOrSurvivor then 500000 else 250000))) := by
 cases b <;>simp [restricted,Disposition.realOnly,Disposition.actualAfter,and_assoc] <;>grind

/-- §1031(e) is an asset-level look-through, only if the effective
    election covers *all* of subchapter K. It confers no blanket
    eligibility on an asset. Fractions refer to ownership of assets. -/
def assets (q : Bool × List Findings) :=
 if !q.1 then some none else
   if q.2.isEmpty || !q.2.all (fun f=>dates f.calendar) then none
   else some (some (q.2.map Disposition.qualifies))
theorem each_asset (q : Bool × List Findings) (v : Option (List Bool)) :
 assets q=some v ↔
 (if q.1 then q.2≠[] ∧ (∀ f∈q.2,dates f.calendar) ∧ v=some (q.2.map Disposition.qualifies)
    else v=none) := by
 cases h:q.1 <;>simp [assets,h] <;>grind
def realEstate (nameDay : Nat) : Findings :=
 ⟨true,true,false,.investment,.investment,false,
    ⟨⟨2024,3,1⟩,some ⟨2024,4,nameDay⟩,⟨2024,6,30⟩,⟨2025,4,15⟩⟩⟩
def below (year : Nat) : Transition :=
 ⟨year*10000+101,year*10000+405,year*10000+629,true,499999⟩
end TaxLaw.ExchangeGainLaw
