import TaxLaw.SeparatedIncome
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions
inductive DerivedFrom where
  | personalServices911d2 (byFirst : Bool)
  | oneBusiness (operatedByFirst : Bool)
  | jointBusiness (distributiveShareFirst : Int)
  | partnershipOrdinary (partnerIsFirst : Bool)
  | separateProperty (firstOwns : Bool)
  | residual
  deriving Repr,ToJson,FromJson
def category879 : DerivedFrom → CommunityKind
  | .personalServices911d2 _ => .otherEarned911
  | .oneBusiness _ | .jointBusiness _ => .tradeBusiness
  | .partnershipOrdinary _ => .partnership
  | .separateProperty _ => .fromSeparateProperty
  | .residual => .remainder
def goesTo (first : Bool) (v : Int) := if first then v else 0
-- Gross and deductions of a jointly operated business use
-- their own respective included share. Losses keep their sign.
def firstShare (v localShare : Int) : DerivedFrom → Int
  | .personalServices911d2 b | .oneBusiness b | .partnershipOrdinary b
  | .separateProperty b => goesTo b v
  | .jointBusiness n => n
  | .residual => localShare

inductive CommunityLaw where | state | foreignCountry | usPossession | none
  deriving DecidableEq,Repr,ToJson,FromJson
structure Circumstances where
  localLaw : CommunityLaw
  treatedAsCommunityUnderThatLaw : Bool
  married7703a : Bool
  atLeastOneNonresidentAlien : Bool
  election6013gorh : Bool
  qualifiesUnder66a : Bool
  deriving Repr,ToJson,FromJson

def regulates (s : Circumstances) :=
  s.localLaw != .none && s.treatedAsCommunityUnderThatLaw &&
    (s.qualifiesUnder66a || (s.married7703a && s.atLeastOneNonresidentAlien && !s.election6013gorh))
def allocated879 (s : Circumstances) (x : DerivedFrom) (value byDefault : Int) :=
  let f := if regulates s then firstShare value byDefault x else byDefault
  (f,value-f)
theorem two_routes (s : Circumstances) (x : DerivedFrom) (v share : Int) :
    (allocated879 s x v share).1+(allocated879 s x v share).2 = v ∧
    (s.election6013gorh → !s.qualifiesUnder66a → allocated879 s x v share = (share,v-share)) ∧
    (regulates s → allocated879 s .residual v share = (share,v-share)) := by
  simp [allocated879,regulates,firstShare]; grind
theorem joint_business (s : Circumstances) (h : regulates s) (x y share on : Int) :
    assigned (category879 (.jointBusiness x)) = .per1402a5 ∧
    assigned (category879 (.partnershipOrdinary true)) = .per1402a5 ∧
    allocated879 s (.jointBusiness x) y share = (x,y-x) ∧
    allocated879 s (.partnershipOrdinary true) on share = (on,0) ∧
    allocated879 s (.partnershipOrdinary false) on share = (0,on) := by
  simp [assigned,category879,allocated879,h,firstShare,goesTo]
theorem labor_and_capital (s : Circumstances) (h : regulates s) (a b : Int) :
    assigned (category879 (.personalServices911d2 true)) = .earnedBy ∧
    assigned (category879 (.separateProperty false)) = .owner ∧
    allocated879 s (.personalServices911d2 true) a b = (a,0) ∧
    allocated879 s (.separateProperty false) a b = (0,a) := by
  simp [assigned,category879,allocated879,h,firstShare,goesTo]
end TaxLaw.OrdinaryBase
