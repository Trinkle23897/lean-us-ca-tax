import TaxLaw.CombinedReportAuthority
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Common retainedVotes majority)
open California.Enterprise (Factor)
deriving instance Repr,ToJson,FromJson for Common

inductive Voter where
  | individual | trust | estate | qualifiedEmployeePlan | limitedPartnership
  | corporationIncludingSAndDeemed23038 | allowedByRegulation | other
  deriving Repr,DecidableEq,ToJson,FromJson

structure Board where
  holder : Voter
  directors : Nat
  electableNow : Nat
  distinctSeatsTransferred : Nat
  retainedOwnership : Bool
  transferAtMostYear : Bool
  revocableDevice : Bool
  disregardByRegulation : Bool
  deriving Repr,ToJson,FromJson

def seats (x : Board) :=
   x.electableNow+if retainedVotes x.retainedOwnership x.transferAtMostYear x.revocableDevice ||
     x.disregardByRegulation then x.distinctSeatsTransferred else 0

def votingControl (x : Board) :=
   if x.directors==0 || x.electableNow+x.distinctSeatsTransferred>x.directors then none
   else some (x.holder != .other && majority (seats x) x.directors)

theorem elect_majority (x : Board) (v : Bool) :
    votingControl x=some v ↔
     x.directors>0 ∧ x.electableNow+x.distinctSeatsTransferred≤x.directors ∧
     (v ↔ x.holder≠.other ∧ x.directors<2*(x.electableNow+
       if x.disregardByRegulation ∨ (x.retainedOwnership ∧ (x.transferAtMostYear ∨ x.revocableDevice))
       then x.distinctSeatsTransferred else 0)) := by
    simp [votingControl]
    rw [Bool.eq_iff_iff (b:=v)]
    simp [majority,seats,retainedVotes];grind

inductive Relative where
  | spouse | ownChild (age : Nat) | spouseChild (age : Nat)
  | parent | sibling | grandparent | grandchild | spouseOfNamedRelative | other
  deriving Repr,ToJson,FromJson

/-- A stepchild who is also an adopted child is entered as ownChild.
    The first result concerns the express §25105(b)(4) family list,
    the second the separate constructive ownership test. -/
def familyVotes : Relative → Bool × Bool
  | .spouse => (true,true)
  | .ownChild a => (true,Multistate.familyAttribution false true a)
  | .spouseChild a => (false,Multistate.familyAttribution false true a)
  | .other => (false,false)
  | _ => (true,false)

def familyList : Relative → Prop
  | .other | .spouseChild .. => False
  | _ => True
def attributedFamily : Relative → Prop
  | .spouse => True
  | .ownChild a | .spouseChild a => a<21
  | _ => False

theorem two_family_tests (p : Relative) (v : Bool × Bool) :
   some (familyVotes p)=some v ↔ (v.1 ↔ familyList p) ∧ (v.2 ↔ attributedFamily p) := by
  obtain ⟨a,b⟩ := v
  cases p <;> simp [familyList,attributedFamily,familyVotes,Multistate.familyAttribution] <;> grind

inductive Intermediary where
  | executorTrusteeGrantor (benefitsSpouseOrChildren : Factor)
  | corporationOrItsGroup (ownsMajority : Bool)
  | partnership (capital : Factor) (limited relatedGeneralPartner : Bool)
  | othersUnderRegulation (share : Factor)
  deriving Repr,ToJson,FromJson

def attributed : Intermediary → Factor
  | .executorTrusteeGrantor x | .othersUnderRegulation x => x
  | .corporationOrItsGroup y => Multistate.indicator y
  | .partnership s l g => Multistate.partnershipAttribution l g s

def indirectShares (xs : List Intermediary) : Option Factor :=
   let shares := xs.map attributed
   if shares.all Multistate.validShare then
      some ⟨(shares.map Factor.here).prod,(shares.map Factor.total).prod⟩ else none

theorem ownership_path (xs : List Intermediary) (v : Factor) :
    indirectShares xs=some v ↔
      (∀ e∈xs,Multistate.validShare (attributed e)) ∧
      v.here=(xs.map fun t => (attributed t).here).prod ∧
      v.total=(xs.map fun t => (attributed t).total).prod := by
  cases v
  simp [indirectShares,Function.comp_def];grind

theorem limited_share (share : Factor) (related : Bool) :
    attributed (.partnership share true related)=
       if related then share else ⟨0,1⟩ := by cases related <;> rfl

def proxyBoard (revocable : Bool) : Board :=
   ⟨.corporationIncludingSAndDeemed23038,10,5,1,true,false,revocable,false⟩
end TaxLaw.CompanyGroupLaw
