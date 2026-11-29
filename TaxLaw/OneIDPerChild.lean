import TaxLaw.UsableChildAmount
import TaxLaw.FamilyRoles
namespace TaxLaw.ParentLaw
open Lean
open FilingCredit
def compareCTC (x : Children) := (actc x,printedChild x)
theorem two_amounts (x : Children) (v : Int × Int) :
   some (compareCTC x) = some v ↔
      v.1 = actc x ∧ v.2 = printedChild x ∧ (childAmount x = none ↔ v.1 ≠ v.2) := by
  cases v; simp [compareCTC,childAmount];grind

def childFacts (c : Calendar) (first : Bool) : PersonQuery :=
  let here := residentChild c first
  let dep := claims c first
  ⟨.timely (identifier (adult c first).employmentSSN),none,
    ⟨dep,dep,true,Kin.age c.childBorn,true,false,here,here,here,
       .timely (identifier c.childEmploymentSSN),true,.complete,true,false⟩⟩
def identity (q : PersonQuery) := (classify q).toOption
def coherentID (p : PersonQuery) :=
    (p.record.cohabitationTestInCalifornia → p.record.cohabitationTestInUS) ∧
    (p.record.bornAliveDiedSameYearAndProofAttached → p.record.age = 0) ∧
    (p.record.listed3514 → p.record.id ≠ .timelyITINRequestGrantedAfterDeadline)
theorem number_and_proof (x : PersonQuery) (v : Roles) :
    identity x = some v ↔ coherentID x ∧ v = roles x.record x.head x.joint ∧
        ¬(v.for24 ∧ v.forODC) := by
  have t := no_double_credit x.record x.head x.joint
  unfold identity classify coherentID
  dsimp only
  split <;> simp [Except.toOption,Bind.bind,Except.bind,throw,throwThe,Pure.pure,Except.pure] <;> grind
inductive Purpose where | child | federalEarned | californiaEarned
   deriving DecidableEq
def pair (k : Purpose) (r : Roles) := match k with
  | .child => (r.for24,r.forODC)
  | .federalEarned => (r.eligibleChild32,r.countsInFederalTable)
  | .californiaEarned => (r.countsInStateTable,r.youngInState)
def forCredit (k : Purpose) (p : PersonQuery) := (identity p).map (pair k)
theorem identity_by_credit (k : Purpose) (p : PersonQuery) (v : Bool × Bool) :
   forCredit k p = some v ↔ coherentID p ∧ v = pair k (roles p.record p.head p.joint) := by
  have t := no_double_credit p.record p.head p.joint
  simp only [forCredit,Option.map_eq_some_iff,number_and_proof]
  grind

def entitled24 (c : Calendar) (b : Bool) := claims c b && c.childEmploymentSSN && (adult c b).employmentSSN
def assignedRoles (c : Calendar) (b : Bool) : Roles :=
 ⟨entitled24 c b,claims c b && !entitled24 c b,
  (expectedRoles c b).qualifyingBeforeSSN,(expectedRoles c b).usEarnedChild,
  (expectedRoles c b).caEarnedChild,residentChild c b && Kin.age c.childBorn < 6⟩
theorem consistent_id (c : Calendar) (b : Bool) (good : proven c) :
    identity (childFacts c b) = some (assignedRoles c b) := by
  have u : Kin.age c.childBorn < 17 := by grind [proven,Kin.age]
  apply (number_and_proof _ _).mpr
  cases f : (adult c b).employmentSSN <;> cases t : c.childEmploymentSSN <;>
   simp [assignedRoles,childFacts,identifier,coherentID,roles,expectedRoles,entitled24,u,f,t,
        ctcFiler,odcFiler,Number.strictWork,Number.filerTIN,Number.dependentTIN,Number.work,Number.state,
        Kin.Identification.works32,Kin.Identification.accepted3514,deceased,commonEIC,
        show (Kin.Identification.itin != .atin) = true by decide,
        show (Kin.Identification.employmentSSN != .atin) = true by decide] <;> grind
theorem without_id_only_federal_count (c : Calendar) (b : Bool) (resident : residentChild c b)
     (itin : !c.childEmploymentSSN) :
    let r := assignedRoles c b
    r.eligibleChild32 ∧ ¬r.countsInFederalTable ∧ r.countsInStateTable ∧
      ¬r.for24 ∧ r.forODC = claims c b := by
   simp [assignedRoles,expectedRoles,entitled24,resident] at *;grind
end TaxLaw.ParentLaw
