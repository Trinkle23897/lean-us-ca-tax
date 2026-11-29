import TaxLaw.StateElectionsAndTiming
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
def sameBoundary (p : Nat × Date) : Option Date :=
  (California.Construction.specifiedDate p.1).bind (fun cutoff =>
    if p.2.valid && cutoff.stamp≤p.2.stamp then some p.2 else none)
theorem change_on_same_day (p : Nat × Date) (v : Date) :
 sameBoundary p=some v ↔ v=p.2 ∧ v.valid ∧ ∃ d, datesAt p.1=[d] ∧ d.stamp≤v.stamp := by
 simp only [←one_cutoff]; cases d:California.Construction.specifiedDate p.1 <;>simp [sameBoundary,d] <;>grind

structure IncomeMeasure where
 forLimitation : Bool
 currentOrFormerRDP : Bool
 under17072 : Int
 federalSameYear : Int
 federalComputedAsSpousesOrFormerSpousesSameFilingStatus : Option Int
 deriving Repr,ToJson,FromJson
def limitationBase (q : IncomeMeasure) :=
 Conform.agi q.forLimitation q.currentOrFormerRDP q.under17072 q.federalSameYear
   q.federalComputedAsSpousesOrFormerSpousesSameFilingStatus
theorem three_measures (q : IncomeMeasure) (v : Int) :
 limitationBase q=some v ↔
  (¬q.forLimitation ∧ q.under17072=v) ∨
  (q.forLimitation ∧ ¬q.currentOrFormerRDP ∧ q.federalSameYear=v) ∨
  (q.forLimitation ∧ q.currentOrFormerRDP ∧
     q.federalComputedAsSpousesOrFormerSpousesSameFilingStatus=some v) := by
   unfold limitationBase Conform.agi;grind
structure WhichTaxable where
  underPart : Conform.TaxPart
  articleTwo : Bool
  netIncome : Int
  unrelated23732 : Int
  deriving Repr,ToJson,FromJson
def meaningOfIncome (q : WhichTaxable) :=
 Conform.companyTI (Conform.companyChapters q.underPart) (q.underPart == .ch4 && q.articleTwo)
   q.netIncome q.unrelated23732
theorem unrelated_alternative (q : WhichTaxable) (v : Int) :
 meaningOfIncome q=some v ↔
  (q.underPart∈[.ch2,.ch2_5,.ch3] ∧ v=q.netIncome) ∨
  (q.underPart=.ch4 ∧ q.articleTwo ∧ v=q.unrelated23732) := by
  simp [meaningOfIncome,Conform.companyTI,Conform.companyChapters];grind

inductive Term where
 | subtitleOrChapter | secretary (appropriate : Bool)
 | reference501 (specificOverride : Bool) | corporation (appropriate : Bool)
 | federalProvision (number : String)
 deriving Repr,ToJson,FromJson
inductive Reading where
 | thisPart (part : Nat) | franchiseTaxBoard | also23701 | includesBank23039
 | includeAllStateModificationsOf (number : String)
 deriving Repr,ToJson,DecidableEq
def translated (company : Bool) : Term → Option Reading
 | .subtitleOrChapter => some (.thisPart (taxPart company))
 | .secretary b => if b then some .franchiseTaxBoard else none
 | .reference501 b => if b then none else some .also23701
 | .corporation b => if company && b then some .includesBank23039 else none
 | .federalProvision s => some (.includeAllStateModificationsOf s)
theorem differences_matter (company : Bool) (q : Term) (v : Reading) :
 translated company q=some v ↔
   (q=.subtitleOrChapter ∧ v=.thisPart (taxPart company)) ∨
   (q=.secretary true ∧ v=.franchiseTaxBoard) ∨
   (q=.reference501 false ∧ v=.also23701) ∨
   (company ∧ q=.corporation true ∧ v=.includesBank23039) ∨
   (∃ s, q=.federalProvision s ∧ v=.includeAllStateModificationsOf s) := by
  cases q <;> simp [translated] <;>grind
end TaxLaw.ConstructionLaw
