import TaxLaw.ContractsOnTheSameStock
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Positions Straddle Instrument)
deriving instance Repr,ToJson,FromJson for Instrument,Positions,Straddle
inductive Subject where
 | commonStock (active overSameOrSubstantiallySimilarOrRelated : Bool)
 | corporationTakingPositionsOffsettingShareholders
 | currency (nonfunctionalDebtOfObligor ordinaryTrading activeInterbank rebutted : Bool)
 | personal (active : Bool)
 deriving ToJson,FromJson,Repr
def ownedType : Subject → Instrument
 | .commonStock a b=>.stock (a && b) false
 | .corporationTakingPositionsOffsettingShareholders=>.stock false true
 | .currency _ t i r=>.currencyOrNonfunctionalDebtInterest (t || (i && !r))
 | .personal a=>.otherPersonal a
inductive Control where
 | self | spouse | consolidated1501 | other
 | throughEntity (recognizedInTaxpayer exceptionByRegulation : Bool)
 deriving ToJson,FromJson,Repr
def attributed : Control → Bool
 | .throughEntity a b=>a && !b
 | .other=>false
 | _=>true
def connectedGroup : Subject → Bool
 | .corporationTakingPositionsOffsettingShareholders=>true
 | _=>false
def statutoryInterest (q : Control × Subject) :=
 (attributed q.1 && Disposition.personalProperty (ownedType q.2),connectedGroup q.2)
def Active : Subject → Prop
 | .commonStock a b=>a ∧ b
 | .corporationTakingPositionsOffsettingShareholders=>True
 | .currency _ a i r=>a ∨ i ∧ ¬r
 | .personal a=>a
theorem asset_and_hedging_unit (q : Control × Subject) (v : Bool × Bool) :
 some (statutoryInterest q)=some v ↔
 (v.1=true ↔ (q.1=.self ∨ q.1=.spouse ∨ q.1=.consolidated1501 ∨ q.1=.throughEntity true false) ∧ Active q.2) ∧
 (v.2=true ↔ q.2=.corporationTakingPositionsOffsettingShareholders) := by
 have a:attributed q.1 ↔ q.1=.self ∨ q.1=.spouse ∨ q.1=.consolidated1501 ∨ q.1=.throughEntity true false:=by
   cases q.1 <;>simp [attributed]
 rw [←a]
 rcases v with ⟨k,h⟩
 cases e:q.2 <;>simp [statutoryInterest,Active,ownedType,Disposition.personalProperty,connectedGroup,e] <;>grind
theorem yes_no (a b : Bool) : some a=some b ↔ (b=true ↔ a=true) := by
 cases a <;>cases b <;>simp
def present (p : Positions) := Disposition.offsets p
theorem presumed_offset (p : Positions) (v : Bool) :
 some (present p)=some v ↔
 (v=true ↔ p.heldBySelfSpouseConsolidatedOrTaxedThroughEntity ∧ 2≤p.instruments.length ∧
  (∀ i∈p.instruments,Disposition.personalProperty i) ∧ ¬p.crossesIdentifiedBoundary ∧
  (p.substantialDiminution ∨ (¬p.rebutted ∧ (p.marketedOffsetOrLowerCombinedMargin ∨
   p.inverseValues ∧ p.sameOrAlteredSimilarMaturityOrOtherPrescribed)))) := by
 rw [yes_no]
 simp [present,Disposition.offsets,Disposition.presumed];grind only

-- Instants in one verified time scale. Compare each position's
-- immediately preceding value with its basis at creation.
structure RiskID where
 made : Nat
 dayCloses : Nat
 regulatoryTime : Option Nat
 clearRecordOfEachOffsetPair : Bool
 inLarger : Bool
 evidenceForEachRequiredComparison : List (Nat × Nat)
 deriving Repr,ToJson,FromJson
def submitted (x : RiskID) :=
 Disposition.identified ⟨x.made<min x.dayCloses (x.regulatoryTime.getD x.dayCloses),
   x.clearRecordOfEachOffsetPair,x.evidenceForEachRequiredComparison.all (fun z=>z.2≤z.1),x.inLarger⟩
theorem identify_before (x : RiskID) (v : Bool) :
 some (submitted x)=some v ↔
 (v=true ↔ x.clearRecordOfEachOffsetPair ∧ ¬x.inLarger ∧ x.made<x.dayCloses ∧
 (∀ t, x.regulatoryTime=some t → x.made<t) ∧ ∀ z∈x.evidenceForEachRequiredComparison,z.2≤z.1) := by
 rw [yes_no]
 cases t:x.regulatoryTime <;>simp [submitted,Disposition.identified,t] <;>grind only [Nat.min_def]
def shortPut : Positions :=
 ⟨true,[.stock true false,.otherPersonal true],false,false,false,true,true,false⟩
end TaxLaw.ReplacementLaw
