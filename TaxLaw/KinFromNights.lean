import TaxLaw.ParentCalendar
namespace TaxLaw.ParentLaw
open Lean
open Kin
-- Both numbers refer to valid numbers supplied on both returns. No
-- credential itself is stored. An ITIN is not an employment SSN.
def identifier (employment : Bool) : Identification :=
  if employment then .employmentSSN else .itin
def recordChild (c : Calendar) (b : Bool) : Candidate :=
  let n := days c b
  let a := adult c b
  let combined := c.first.childSupport + c.second.childSupport
  {Cases.daughter with
   born:=c.childBorn,idTimely:=identifier c.childEmploymentSSN,
   livedTogetherUS:=n,livedTogetherCA:=n,providedByFiler:=a.childSupport,
   qualifyingChildOfOther:=!residentChild c b,totalSupport:=combined+c.unrelatedSupport,
   release:= if relinquished c then some ⟨!residentChild c b,true,combined,365,true⟩ else none}
def expectedRoles (c : Calendar) (b : Bool) : Qualifications :=
  let dep := claims c b
  let here := residentChild c b
  ⟨1,dep,false,dep,dep,here,here && c.childEmploymentSSN,here,here,age c.childBorn < 6,c.childEmploymentSSN⟩
theorem matched_kin (c : Calendar) (b : Bool) (h : proven c) :
    Kin.assess 19900801 (recordChild c b) true = expectedRoles c b := by
  have k : 2013 ≤ c.childBorn.year ∧ c.childBorn.year ≤ 2024 := by grind [proven]
  have y : c.childBorn.stamp > 19900801 := by unfold California.Date.stamp;omega
  have a : age c.childBorn < 13 ∧ age c.childBorn < 17 ∧ age c.childBorn < 19 := by unfold age;omega
  by_cases r : 183 ≤ days c b <;> cases e : relinquished c <;> cases t : c.childEmploymentSSN <;>
    simp [expectedRoles,recordChild,Kin.assess,claims,residentChild,shared,
      childLink,ageTest,relative,identifier,Identification.works32,Identification.accepted3514,
      Cases.daughter,y,a.1,a.2.1,a.2.2,r,e,t]
theorem no_conflicting_roles (c : Calendar) :
    ¬ Kin.collision (expectedRoles c true) (expectedRoles c false) ∧
      claims c true ≠ claims c false ∧ residentChild c true ≠ residentChild c false := by
  have f := nights_resolve c true
  have s := nights_resolve c false
  simp only [Kin.collision,expectedRoles,claims]
  grind

structure Side where
  family : Calendar
  first : Bool
  deriving Repr,ToJson,FromJson
def allowedDependent (x : Side) :=
  if proven x.family then some (claims x.family x.first) else none
def testCustody (x : Side) :=
  if proven x.family then some (residentChild x.family x.first) else none
theorem dependency (x : Side) (b : Bool) :
    allowedDependent x = some b ↔ proven x.family ∧
       (b = true ↔ (IsReleased (transferInput x.family) ↔ x.first ≠ livesWithFirst x.family)) := by
  have h := unique_claimant x.family x.first
  unfold allowedDependent
  split <;> simp_all <;> grind
theorem under_thirteen (x : Side) (b : Bool) :
    testCustody x = some b ↔ proven x.family ∧ (b = true ↔ x.first = livesWithFirst x.family) := by
  have h := nights_resolve x.family x.first
  unfold testCustody
  split <;> simp_all <;> grind
end TaxLaw.ParentLaw
