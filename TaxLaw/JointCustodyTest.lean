import TaxLaw.ReadingGroup
import TaxLaw.HousingCredit
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual (Filing)
open California (FamilyCredit)

-- Days are principal-abode days under the qualifying order or pending
-- proceeding. Nights controlling §152(e) are a separate determination.
inductive CustodyWriting where
  | underDissolution | underSeparateMaintenance
  | writtenPendingProceeding | noQualifyingInstrument
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Offspring where
  | naturalOrAdopted | stepchild | ownDescendant | other
  deriving DecidableEq, Repr, ToJson, FromJson
/-- For a dependent parent, the cost denominator can be the cost of a separate home. -/
inductive ParentPlace where
  | none | withClaimant | elsewhere (cost : Kin.Cost)
  deriving Repr, ToJson, FromJson
structure CareHome where
  filing : Filing
  household : Kin.Cost
  eligibleForHeadOrSurvivor : Bool
  separateAllYear : Bool
  separateLastSixMonths : Bool
  relation : Offspring
  marriedChild : Bool
  allowed17054ForChild : Bool
  order : CustodyWriting
  daysInClaimantsHome : Nat
  dependentParentsPrincipalAbode : ParentPlace
  line35 : Nat
  deriving Repr, ToJson, FromJson

def hasChild (x : CareHome) :=
  x.relation != .other && (!x.marriedChild || x.allowed17054ForChild)
def application (x : CareHome) : PersonalCredit.FamilyCase :=
  ⟨x.filing,Kin.maintains x.household,x.eligibleForHeadOrSurvivor,x.separateAllYear,
    x.separateLastSixMonths, x.order != .noQualifyingInstrument && hasChild x,
    x.daysInClaimantsHome,false,x.line35⟩
def parentCost (x : CareHome) := match x.dependentParentsPrincipalAbode with
  | .none => Kin.Cost.mk 0 0
  | .withClaimant => x.household
  | .elsewhere home => home
def validHome (x : CareHome) :=
  x.daysInClaimantsHome ≤ 365 && x.household.paid ≤ x.household.total &&
   (parentCost x).paid ≤ (parentCost x).total && (!x.separateAllYear || x.separateLastSixMonths)
def permittedChild (x : CareHome) : Prop :=
  (x.filing = .single ∨ x.filing = .mfs ∧ x.separateAllYear) ∧
  x.order ≠ .noQualifyingInstrument ∧ x.relation ≠ .other ∧
  (x.marriedChild → x.allowed17054ForChild) ∧
  146 ≤ x.daysInClaimantsHome ∧ x.daysInClaimantsHome ≤ 219
def permittedParent (x : CareHome) : Prop :=
  x.filing = .mfs ∧ x.separateLastSixMonths ∧ !x.eligibleForHeadOrSurvivor ∧
    (parentCost x).paid ≤ (parentCost x).total ∧ 2*(parentCost x).paid > (parentCost x).total
def paysForHouse (x : CareHome) : Prop :=
  x.household.paid ≤ x.household.total ∧ 2*x.household.paid > x.household.total ∧ !x.eligibleForHeadOrSurvivor
def choice (x : CareHome) : FamilyCredit :=
  if PersonalCredit.jointCustody (application x) && Kin.maintains x.household && !x.eligibleForHeadOrSurvivor
     then .jointCustody
  else if x.filing == .mfs && x.separateLastSixMonths && Kin.maintains (parentCost x) && !x.eligibleForHeadOrSurvivor
     then .dependentParent
  else .noClaim
-- Both statutory grounds have the same amount on the same line 35.
-- Select joint custody if both qualify. Never stack the two credits.
def Ground (x : CareHome) : FamilyCredit → Prop
  | .jointCustody => paysForHouse x ∧ permittedChild x
  | .dependentParent => ¬(paysForHouse x ∧ permittedChild x) ∧ permittedParent x
  | .noClaim => ¬(paysForHouse x ∧ permittedChild x) ∧ ¬permittedParent x
theorem allowed_ground (x : CareHome) (c : FamilyCredit) :
    choice x = c ↔ Ground x c := by
  unfold choice
  split <;> (try split) <;> (try split) <;>
    cases c <;> simp [application,Kin.maintains,PersonalCredit.jointCustody,hasChild,
                       Ground,permittedChild,permittedParent,paysForHouse] at * <;> grind

def amount610 (base : Nat) := min 610 (California.percent base 30)
theorem credit_once (x : CareHome) :
   California.familyCredit x.filing x.line35 (choice x) =
     (if choice x = .noClaim then 0 else amount610 x.line35) := by
  cases e : choice x
  · simp [California.familyCredit]
  · obtain f|⟨f,_⟩ := ((allowed_ground _ _).mp e).2.1 <;>
      simp [California.familyCredit,California.narrow,f,amount610,California.pos]
  · have f := ((allowed_ground _ _).mp e).2.1
    simp [California.familyCredit,f,amount610,California.pos]
def credit170 (x : CareHome) : Option (FamilyCredit × Int) :=
  if validHome x then some (choice x, California.familyCredit x.filing x.line35 (choice x)) else none
theorem one_state_family_credit (x : CareHome) (r : FamilyCredit × Int) :
    credit170 x = some r ↔ validHome x ∧ Ground x r.1 ∧
      r.2 = (if r.1 = .noClaim then 0 else amount610 x.line35) := by
  cases r
  simp only [credit170,credit_once,←allowed_ground]
  split <;> simp_all <;> grind
def parallelHomes (d : Nat) : CareHome :=
  ⟨.mfs,⟨20000,12500⟩,false,true,true,.naturalOrAdopted,false,false,
    .underSeparateMaintenance,d,.elsewhere ⟨9000,6100⟩,2150⟩
end TaxLaw.ParentLaw
