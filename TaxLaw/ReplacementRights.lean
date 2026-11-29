import TaxLaw.RepairOrMove
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Display)
def panel (ca : Bool) (q : Display) :=
 Disposition.displayElection (if ca then .companyCA else .federal) q
def OperativeAd (q : Display) :=
 q.rigidPermanentPublicAd ∧ q.timelyElection ∧ (q.revokeRequested → ¬q.agencyConsent)
theorem display_consent (ca : Bool) (q : Display) (v : Bool) :
 panel ca q=some v ↔ (ca → OperativeAd q → q.expense24356dot2) ∧
    (v=true ↔ OperativeAd q ∧ (¬ca → ¬q.federal179)) := by
 cases ca <;>simp [panel,OperativeAd,Disposition.displayElection] <;>grind
/-- The purchased real interest can be of a different kind. -/
def replacementInterest (ca : Bool) (x : Display × Bool × Bool) :=
 (panel ca x.1).map (fun treated=>treated && x.2.1 && x.2.2)
theorem no_identity_required (ca : Bool) (x : Display × Bool × Bool) (v : Bool) :
 replacementInterest ca x=some v ↔ (ca → OperativeAd x.1 → x.1.expense24356dot2) ∧
    (v=true ↔ x.2.1 ∧ x.2.2 ∧ OperativeAd x.1 ∧ (¬ca → ¬x.1.federal179)) := by
 cases ca <;>simp [replacementInterest,panel,Disposition.displayElection,OperativeAd] <;>grind

inductive Lookup where | holding | capital | mainHome
 deriving DecidableEq,ToJson,FromJson,Repr
def referred : Lookup → String | .holding=>"1223" | .capital=>"1231(a)" | .mainHome=>"121"
theorem statute_to_apply (q : Lookup) (v : String) :
 some (referred q)=some v ↔ (q=.holding ∧ v="1223") ∨ (q=.capital ∧ v="1231(a)") ∨
    (q=.mainHome ∧ v="121") := by cases q <;>simp [referred] <;>grind
def poster : Display:=⟨true,true,true,false,true,true⟩
def farmLoss : Program := .disease true true
end TaxLaw.ReplacementLaw
