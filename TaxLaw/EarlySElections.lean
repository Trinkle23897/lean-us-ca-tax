import TaxLaw.FringeAndForeign
namespace TaxLaw.SubSLaw
open Lean
structure Revision where
 lastAndFirstStarts : California.Date × California.Date
 adjacentTaxPeriods : Bool
 electedFormer1372a : Bool
 consistentReference : Bool
 lastYearElected : Bool
 firstYearS : Bool
 distributedOldUTIYearStart : Option California.Date
 electionYearCarryToFirstPostYear : Nat
 deriving Repr,ToJson,FromJson
def revisionApplies (x : Revision) :=
 let t:=x.lastAndFirstStarts
 t.1.valid && t.2.valid && t.1.year<1983 && 1983≤t.2.year &&
 x.adjacentTaxPeriods && !x.distributedOldUTIYearStart.any (fun d=> !d.valid)
structure After1982 where
 countsAs1362 : Bool
 includesCorrespondingOldProvision : Bool
 former1375dfContinue : Bool
 treatedAsNewYear : Nat
 deriving Repr,DecidableEq,ToJson
def revision (ca : Bool) (x : Revision) : Option After1982 :=
 if ca then some ⟨false,false,false,0⟩
 else if revisionApplies x then
   some ⟨x.electedFormer1372a,x.consistentReference,
     x.lastYearElected && x.distributedOldUTIYearStart.any (fun d=>d.year<1983),
     if x.lastYearElected && x.firstYearS then x.electionYearCarryToFirstPostYear else 0⟩
 else none
theorem former_language (ca : Bool) (x : Revision) (v : After1982) :
 revision ca x=some v ↔
 (ca ∨ revisionApplies x) ∧
 (v.countsAs1362=true ↔ ¬ca ∧ x.electedFormer1372a) ∧
 (v.includesCorrespondingOldProvision=true ↔ ¬ca ∧ x.consistentReference) ∧
 (v.former1375dfContinue=true ↔ ¬ca ∧ x.lastYearElected ∧
     ∃ t,x.distributedOldUTIYearStart=some t ∧ t.year<1983) ∧
 v.treatedAsNewYear=(if ¬ca ∧ x.lastYearElected ∧ x.firstYearS then
     x.electionYearCarryToFirstPostYear else 0) := by
 cases v
 cases ca <;> cases z:x.distributedOldUTIYearStart <;> simp [revision,z] <;>grind
def oldHolder : Revision :=
 ⟨(⟨1982,10,1⟩,⟨1983,10,1⟩),true,true,true,true,true,some ⟨1982,10,1⟩,1800⟩
-- §§1373 and 1379 alone have no force by incorporation here.
theorem exclusions (q : Foreign) (x : Revision) :
 abroad true q=(false,false) ∧ revision true x=some ⟨false,false,false,0⟩ := ⟨rfl,rfl⟩
end TaxLaw.SubSLaw
