import TaxLaw.TransferOfLinkedInterests

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CompanyGroupLaw (Board Voter Relative Intermediary ControlYear Membership)
open California (Date)

structure TitleVotes where
  units : Nat
  relative : Option Relative := none
  indirect : List Intermediary := []
  voteTransfer : Bool := false
  noLongerThanYear : Bool := false
  revocableDevice : Bool := false
  ignoredByFTB : Bool := false
  deriving Repr, FromJson, ToJson
def viaFamilyTrust : Intermediary → Bool
  | .executorTrusteeGrantor _ => true
  | _ => false
def countedVotes (family : Bool) (voter : Voter) (t : TitleVotes) : Option Rat := do
  let share ← CompanyGroupLaw.indirectShares t.indirect
  let transfer := !t.voteTransfer || t.ignoredByFTB ||
    Multistate.retainedVotes true t.noLongerThanYear t.revocableDevice
  -- The family pool does not use §25105(e)(1). If a spouse or
  -- child is a beneficiary, enter their beneficial shares instead.
  let trust := !t.indirect.any viaFamilyTrust || (!family && voter == .individual)
  let connected := t.relative.all fun r =>
    let u := CompanyGroupLaw.familyVotes r
    voter == .individual && (if family then u.1 else u.2)
  return if transfer && trust && connected then (t.units:Rat)*share.here/share.total else 0

inductive BoardRights where
  | seats (board : Board)
  -- One class, ordinary majority wins all seats. Lots must
  -- include exactly the direct and attributed stock under test.
  | simple (owner : Voter) (allVotes : Nat) (lots : List TitleVotes)
  deriving Repr, FromJson, ToJson
def owner25105 : BoardRights → Voter
  | .seats b => b.holder
  | .simple v .. => v
def voteLots : BoardRights → List TitleVotes
  | .seats _ => []
  | .simple _ _ lots => lots
def evidenceBoard (family : Bool) : BoardRights → Option Bool
  | .seats b => CompanyGroupLaw.votingControl b
  | .simple v allVotes lots => do
    let counted ← lots.mapM (countedVotes family v)
    guard (allVotes > 0 && counted.sum ≤ allVotes)
    return v != .other && 2*counted.sum > (allVotes:Rat)
def routeForBoards (family chain : Bool) (members : Nat) (xs : List BoardRights) : Option Bool := do
  if xs.isEmpty then return false
  guard (xs.length == (if chain then members-1 else members))
  let subject := owner25105 (← xs.head?)
  guard ((!chain || subject == .corporationIncludingSAndDeemed23038) &&
    (!family || subject == .individual) && xs.all (fun x => owner25105 x == subject))
  let boards ← xs.mapM (evidenceBoard family)
  return boards.all id

structure MembershipGap where
  began : Date
  restored : Option Date
  immediatelyAfterDisposition : Bool
  ftbContinuesGroup : Bool
  deriving Repr, FromJson, ToJson
def validGap (g : MembershipGap) :=
  g.began.valid && g.began.year ≤ 2025 &&
    g.restored.all (fun d => d.valid && g.began.stamp ≤ d.stamp) &&
    (!g.immediatelyAfterDisposition || g.restored.any (fun d => d.stamp == g.began.stamp))
def withinTwoYears25105 (g : MembershipGap) :=
  g.restored.any (fun d => d.stamp ≤ (ISO.afterMonths g.began 24).stamp)

structure MembershipProof where
  -- The first chain link is from the parent alone. Later
  -- positions pool shares of the parent and prior links only.
  chain : List BoardRights := []
  samePerson : List BoardRights := []
  family : List BoardRights := []
  requestedAndProvedIndependent482Control : Bool := false
  otherwiseCombinedUnder25101Or15 : Bool
  gap : Option MembershipGap := none
  multipleGroups : Bool := false
  electedHere : Bool := false
  previousChoice : Option Bool := none
  approvedRevocation : Bool := false
  -- Includes state corporation status, ordered chain, identity
  -- of holders and family, disjoint shares, titles and all
  -- regulations as applied to the instruments and intermediaries.
  corporationsRoutesAndInstrumentsVerified : Bool
  deriving Repr, FromJson, ToJson
def allGroupBoards (m : MembershipProof) := m.chain++m.samePerson++m.family
def corporateControl25105 (j : JoinedEntities) (s : MembershipProof) : Option ControlYear := do
  guard (s.corporationsRoutesAndInstrumentsVerified && s.gap.all validGap && validLinkedGroup j &&
    (linkedGroup j).all (fun q => corporate269B q.kind))
  let n := (linkedGroup j).length
  let chain ← routeForBoards false true n s.chain
  let same ← routeForBoards false false n s.samePerson
  let family ← routeForBoards true false n s.family
  let p : Multistate.Common :=
    ⟨2025,n,chain,same,group25105 j,family,s.requestedAndProvedIndependent482Control,
      s.otherwiseCombinedUnder25101Or15,s.multipleGroups,s.electedHere⟩
  return ⟨p,s.gap.isSome,s.gap.any (·.immediatelyAfterDisposition),s.gap.any withinTwoYears25105,
    s.gap.any (·.ftbContinuesGroup),s.previousChoice,s.approvedRevocation⟩
def decideMembership (j : JoinedEntities) (s : MembershipProof) : Option Membership :=
  (corporateControl25105 j s).bind CompanyGroupLaw.stateGroup

def noOtherGroup : MembershipProof :=
  {otherwiseCombinedUnder25101Or15 := true,corporationsRoutesAndInstrumentsVerified := true}
def ordinaryStockOnly : JoinedEntities :=
  let e : LinkedMember := ⟨.domestic,⟨100,100,100⟩,[],100,100⟩
  {first := e,second := e,terms := [],ownershipTransferTermsAndHistoricalStatusVerified := true}
def child'sGroup (age : Nat) (excludeFamily : Bool) : MembershipProof :=
  let titles : List TitleVotes :=
    [{units := 50},{units := 20,relative := some (.ownChild age),indirect := [.partnership ⟨1,5⟩ false false]}]
  let rights := List.replicate 2 (BoardRights.simple .individual 100 titles)
  {noOtherGroup with samePerson := rights,family := rights,requestedAndProvedIndependent482Control := excludeFamily}
theorem independent_family_does_not_cancel_other_control :
    let member := fun n ex => (decideMembership ordinaryStockOnly (child'sGroup n ex)).map (·.includedOnThisReport)
    member 20 true = some true ∧ member 21 true = some false ∧ member 21 false = some true :=
  by decide +kernel
def secondAnniversary (day : Nat) (revoked : Bool) : MembershipProof :=
  {noOtherGroup with
    gap := some ⟨⟨2024,1,8⟩,some ⟨2026,1,day⟩,false,true⟩,
    multipleGroups := true,electedHere := true,previousChoice := some false,approvedRevocation := revoked}
theorem continuity_and_binding_choice :
    let member := fun n v => (decideMembership ordinaryStockOnly (secondAnniversary n v)).map (·.includedOnThisReport)
    member 8 false = some false ∧ member 8 true = some true ∧ member 9 true = some false :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
