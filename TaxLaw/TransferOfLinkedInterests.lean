import TaxLaw.CompanyBusinessTests
import TaxLaw.CorporationsOperatingTogether
import TaxLaw.CorporateRestrictions

namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive Entity269B where
  | domestic | foreign | partnership | trust | estate | association | otherActivity
  deriving Repr, FromJson, ToJson, DecidableEq
def corporate269B (e : Entity269B) := e == .domestic || e == .foreign

-- Columns within each entity use common units. The state stapling
-- test counts ownership of stock possessing voting power. Federal
-- stock attribution uses federal votes and value.
structure EquityUnits where
  value : Nat
  votes : Nat
  votingStock : Nat
  deriving Repr, FromJson, ToJson, DecidableEq
def totalEquityUnits (shares : List EquityUnits) : EquityUnits :=
  ⟨(shares.map (·.value)).sum,(shares.map (·.votes)).sum,(shares.map (·.votingStock)).sum⟩
structure LinkedMember where
  kind : Entity269B
  independent : EquityUnits
  -- Positions in the list correspond to the same transfer terms.
  bound : List EquityUnits
  -- Include indirect interests under §958(a)(2),(3) and §318(a)(4) options.
  usVotes : Nat
  usValue : Nat
  deriving Repr, FromJson, ToJson
def tied269B (s : LinkedMember) := totalEquityUnits s.bound
def total269B (s : LinkedMember) := totalEquityUnits (s.independent :: s.bound)
def majorityByValue269B (s : LinkedMember) : Bool := 2*(tied269B s).value > (total269B s).value
def majorityByVotingStock (s : LinkedMember) : Bool := 2*(tied269B s).votingStock > (total269B s).votingStock
def foreignOwned269B (s : LinkedMember) :=
  2*s.usVotes < (total269B s).votes && 2*s.usValue < (total269B s).value
def attributedByStaple (s : LinkedMember) : Elections.Holding :=
  let linked := tied269B s
  let all := total269B s
  ⟨⟨linked.votes,all.votes⟩,⟨linked.value,all.value⟩⟩

structure TransferTerm where
  -- By form or terms one interest transfers with another.
  -- Reg. §1.269B-1(b)(1) specifically tests required transfers.
  transferRequired : Bool
  sameOrRelatedPersons : Bool := false
  commissionerDisregards : Bool := false
  deriving Repr, FromJson, ToJson
inductive HistoricStaple where
  | none | continuing1983Treaty | qualifiedPuertoRican1983 | election1984InForce
  deriving DecidableEq, Repr, FromJson, ToJson
structure JoinedEntities where
  first : LinkedMember
  second : LinkedMember
  others : List LinkedMember := []
  terms : List TransferTerm
  -- §§269B(a)(1),(2) operate pairwise. Repeat with different
  -- leading pairs when more than two entities are involved.
  commissionerAcceptsForeignOwnership : Bool := false
  avoidancePurpose : Bool := false
  historical : HistoricStaple := .none
  grandfatheredREIT : Bool := false
  previouslyDeemedDomestic : Bool := false
  validElection1504d : Bool := false
  ownershipTransferTermsAndHistoricalStatusVerified : Bool
  deriving Repr, FromJson, ToJson
def testedPair (x : JoinedEntities) := [x.first,x.second]
def linkedGroup (x : JoinedEntities) := x.first :: x.second :: x.others
def mixedPair (x : JoinedEntities) :=
  (x.first.kind == .domestic && x.second.kind == .foreign) ||
  (x.first.kind == .foreign && x.second.kind == .domestic)
def requiredMajority (x : JoinedEntities) (test : TransferTerm → Bool) (s : LinkedMember) : Bool :=
  let classes := (x.terms.zip s.bound).filter (fun p => p.1.transferRequired && test p.1)
  2*(classes.map (fun p => p.2.value)).sum > (total269B s).value
def mayDisregard269B (x : JoinedEntities) :=
  mixedPair x && x.avoidancePurpose && (testedPair x).all (requiredMajority x (·.sameOrRelatedPersons))
def validLinkedMember (n : Nat) (s : LinkedMember) :=
  let all := total269B s
  s.bound.length == n && all.value > 0 && s.usVotes ≤ all.votes && s.usValue ≤ all.value &&
    (!corporate269B s.kind || (all.votes > 0 && all.votingStock > 0))
def validLinkedGroup (x : JoinedEntities) :=
  x.ownershipTransferTermsAndHistoricalStatusVerified &&
  (linkedGroup x).all (validLinkedMember x.terms.length) &&
  (!x.terms.any (·.commissionerDisregards) || mayDisregard269B x) &&
  (mixedPair x || (x.historical == .none && !x.previouslyDeemedDomestic && !x.validElection1504d))
def bothForeignOwned (x : JoinedEntities) :=
  x.commissionerAcceptsForeignOwnership && (testedPair x).all foreignOwned269B
def domestic269B (x : JoinedEntities) :=
  mixedPair x && (testedPair x).all (requiredMajority x (!·.commissionerDisregards)) &&
    !bothForeignOwned x && x.historical == .none
def group25105 (x : JoinedEntities) :=
  (linkedGroup x).all (fun s => corporate269B s.kind && majorityByVotingStock s)
structure Result269B where
  aggregateForRIC : Bool
  aggregateForREIT : Bool
  attributeStock1563 : Bool
  ownByHistoricalElection : Bool
  deemedDomestic : Bool
  deemedReorganizationF : Bool
  foreignExclusion1504 : Bool
  domesticForCertainCreditAndInterestRules : Bool
  stateStapled : Bool
  deriving DecidableEq, Repr, ToJson
def linkedStatus (x : JoinedEntities) : Option Result269B := do
  guard (validLinkedGroup x)
  let all := (linkedGroup x).all majorityByValue269B
  let stock := !x.terms.isEmpty && (testedPair x).all (fun s => corporate269B s.kind)
  let home := domestic269B x
  return ⟨all,all && !x.grandfatheredREIT,stock,stock && x.historical == .election1984InForce,home,
    x.previouslyDeemedDomestic != home,mixedPair x && !x.validElection1504d,home,group25105 x⟩

def linkedOwners (value votes : Nat) : JoinedEntities :=
  let a : LinkedMember :=
    ⟨.domestic,⟨10000-value,10000-votes,10000-votes⟩,[⟨value,votes,votes⟩],5000,5000⟩
  {first := a,second := {a with kind := .foreign},terms := [{transferRequired := true}],
    previouslyDeemedDomestic := true,ownershipTransferTermsAndHistoricalStatusVerified := true}
theorem voting_stock_and_value_are_distinct :
    let tests := fun x => (linkedStatus x).map (fun z => (z.attributeStock1563,z.deemedDomestic,z.stateStapled))
    tests (linkedOwners 5000 5001) = some (true,false,true) ∧
    tests (linkedOwners 5001 5000) = some (true,true,false) := by decide +kernel

def usInvestors (votes : Nat) : JoinedEntities :=
  let s := linkedOwners 8000 5001
  {s with first := {s.first with usVotes := 4999,usValue := 4999},
          second := {s.second with usVotes := votes,usValue := 4999},
          commissionerAcceptsForeignOwnership := true}
theorem foreign_control_and_change_of_status :
    let home := fun n => (linkedStatus (usInvestors n)).map fun r =>
      (r.deemedDomestic,r.deemedReorganizationF,r.foreignExclusion1504,r.aggregateForRIC)
    home 4999 = some (false,true,true,true) ∧ home 5000 = some (true,false,true,true) ∧
    Overhead.deemUS ⟨true,true,8000,8000,4999,true⟩ = false ∧
    Overhead.deemUS ⟨true,true,8000,8000,5000,true⟩ = true := by decide +kernel

def oppositeClasses : JoinedEntities :=
  let a : LinkedMember := ⟨.domestic,⟨0,0,0⟩,[⟨75,75,75⟩,⟨25,25,25⟩],50,50⟩
  {first := a,second := {a with kind := .foreign,bound := a.bound.reverse},
   terms := List.replicate 2 { transferRequired := true },
   ownershipTransferTermsAndHistoricalStatusVerified := true}
theorem classes_aggregate_before_comparison :
    (linkedStatus oppositeClasses).map (·.deemedDomestic) = some true ∧
    (linkedStatus {oppositeClasses with historical := .continuing1983Treaty}).map (·.deemedDomestic) = some false ∧
    (linkedStatus {oppositeClasses with
      avoidancePurpose := true,terms := [⟨true,true,true⟩,⟨true,true,false⟩]}).map
      (fun v => (v.deemedDomestic,v.attributeStock1563)) =
      some (false,true) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
