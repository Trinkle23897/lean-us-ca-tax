import TaxLaw.ForeignStockDistributed
namespace TaxLaw.AssetCharacterLaw
open Lean
deriving instance Repr,ToJson,FromJson for Assets.OID
deriving instance Repr,ToJson for Assets.AdjustedOID

def number (p : Nat × Nat) := Assets.number1223 p.1 p.2
theorem one_less (p : Nat × Nat) (v : Nat) :
 some (number p)=some v ↔ (20100101≤p.1 ∧ 4≤p.2 ∧ p.2≤16 → v+1=p.2) ∧
   (p.1<20100101 ∨ p.2<4 ∨ 16<p.2 → v=p.2) := by simp [number,Assets.number1223];grind

/-- The qualifying RTC 18038.5 amount must be established under
    the applicable prior law. Lack of a prior-law finding is not zero. -/
def addedDays (p : Option Nat × Nat) := p.1.map (fun n=>if n=0 then 0 else p.2)
theorem earlier_deferral (q : Option Nat × Nat) (v : Nat) :
 addedDays q=some v ↔ (q.1=some 0 ∧ v=0) ∨
   ((∃ t, q.1=some t ∧ 0<t) ∧ v=q.2) := by
 simp only [addedDays,Option.map_eq_some_iff];grind

def namedEvent (x : Bool × California.Date) :=
 if x.2.valid then some (x.1 && x.2.stamp==20100909) else none
theorem this_disaster (q : Bool × California.Date) (v : Bool) :
 namedEvent q=some v ↔ q.2.valid ∧ (v=true ↔ q.1 ∧ q.2.stamp=20100909) := by
 cases v <;>simp [namedEvent] <;>grind

/-- One federal source of treatment. No inference about the
    disposition's character under independent federal or state rules. -/
inductive Origin where
 | preferred301of110343 | partVIofP | amendment126aOf114113 | other
 deriving DecidableEq,Repr,FromJson,ToJson
def barredSource (k x : Origin) := x==k
theorem this_reference_only (k x : Origin) (v : Bool) :
 some (barredSource k x)=some v ↔ (v=true ↔ x=k) := by cases v <;>simp [barredSource]

inductive Result where | outside | adopted | stateTerms
 deriving DecidableEq,Repr,ToJson
/-- Membership in the specified chapter and adopted vintage must be
    verified before concluding conformity. -/
def calChapter (q : Bool × Option Bool) :=
 if !q.1 then some Result.outside
 else q.2.map (fun x=>if x then Result.stateTerms else Result.adopted)
theorem precedence (q : Bool × Option Bool) (v : Result) :
 calChapter q=some v ↔ (¬q.1 ∧ v=.outside) ∨
   (q.1 ∧ ((q.2=some true ∧ v=.stateTerms) ∨ (q.2=some false ∧ v=.adopted))) := by
 cases h:q.1 <;>simp [calChapter,h,Option.map_eq_some_iff] <;>grind

def localObligation (x : Bool × Option Bool) := x.2
theorem principal_and_coupon (q : Bool × Option Bool) (v : Bool) :
 localObligation q=some v ↔ (q.2=some v ∧ localObligation (!q.1,q.2)=some v) := by simp [localObligation]
def oid := Assets.adjustedOID
theorem discount_dates (q : Assets.OID) (v : Assets.AdjustedOID) :
 some (oid q)=some v ↔
  v.beforeTerminalUseFederal=(if ¬q.terminalYear ∧ 19870101≤q.start then some q.federalIncluded else none) ∧
  v.additionalInTerminalYear=(if q.issued>19841231 ∧ q.terminalYear then q.pre1987FederalLessCA else 0) ∧
  (v.acceleratedPoolRules=true ↔ q.start≥19980101) ∧
  v.section481QuarterDollars=(if v.acceleratedPoolRules ∧ q.taxableYearsSinceFirst1998<4 then q.pooled481 else 0) := by
 cases v; simp [oid,Assets.adjustedOID];grind
def maturity (lastYear : Bool) : Assets.OID := ⟨20250101,19850101,lastYear,920,275,0,27⟩
end TaxLaw.AssetCharacterLaw
