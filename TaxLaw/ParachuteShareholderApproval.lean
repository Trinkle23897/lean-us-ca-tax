import TaxLaw.ParachuteControlAndPayee

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive ParachutePlanAccount where
  | none | trust401aExempt501a | annuity403a | simplified408k | simple408p
  deriving Repr, DecidableEq, FromJson, ToJson
def ignoreAlienShareholder (x : SmallFirm.Owner) :=
  match x.typeOf with
  | .individual _ => {x with typeOf := .individual false}
  | _ => x
def small280G (d : Date) (firm : SmallFirm.Company) :=
  SmallFirm.small false d {firm with owners := firm.owners.map ignoreAlienShareholder}

structure EntityStake where
  stockValue : Nat
  allGrossAssets : Nat
  allIssuerStock : Nat
  deriving Repr, FromJson, ToJson
def confirmedStake (s : EntityStake) :=
  s.allIssuerStock > 0 && s.allGrossAssets > 0 && s.stockValue ≤ min s.allGrossAssets s.allIssuerStock
def substantialEntityStock (s : EntityStake) : Bool := 3*s.stockValue ≥ s.allGrossAssets
def ownersMustApprove (s : EntityStake) := substantialEntityStock s && 100*s.stockValue > s.allIssuerStock

structure ChangedFirm where
  -- The §1361(b) test uses the relevant single member.
  memberBefore : SmallFirm.Company
  exemptBeforeAndAfterUnderQ5 : Bool := false
  affiliateLinks1504IgnoringB : List Elections.Holding := []
  -- Tradability otherwise includes all members, dealers and
  -- indirectly held stock in a quoted entity.
  ordinaryTraded : Bool := false
  preferred1504a4Traded : Bool := false
  publicEntities : List EntityStake := []
  deriving Repr, FromJson, ToJson
def validChangedFirm (s : ChangedFirm) :=
  s.affiliateLinks1504IgnoringB.all Elections.affiliatedShares && s.publicEntities.all confirmedStake
def private280G (s : ChangedFirm) (impairsPreferred : Bool) :=
  !s.ordinaryTraded && !(s.preferred1504a4Traded && impairsPreferred) &&
    !s.publicEntities.any substantialEntityStock

structure EntityConsent where
  stake : EntityStake
  authorizedEligibleRepresentative : Bool
  -- If required, a separate owner vote after Q/A-7(b)(4).
  eligibleOwners : Nat := 0
  approvingOwners : Nat := 0
  deriving Repr, FromJson, ToJson
structure ShareVote where
  votes : Nat
  approves : Bool
  excludedUnder318AndQ7 : Bool := false
  entity : Option EntityConsent := none
  deriving Repr, FromJson, ToJson
structure ParachuteApproval where
  recordDay : Date
  shareholders : List ShareVote
  bindingSeparateVoteAndChangeIndependent : Bool
  allMaterialFactsDisclosedToEveryEligibleHolderBeforeVote : Bool
  deriving Repr, FromJson, ToJson
def validApproval280G (s : ParachuteApproval) :=
  s.recordDay.valid && s.shareholders.all (fun v =>
    v.entity.all (fun h => confirmedStake h.stake && h.approvingOwners ≤ h.eligibleOwners))
def effectiveApproval (v : ShareVote) :=
  v.approves && v.entity.all fun h =>
    h.authorizedEligibleRepresentative &&
      (!ownersMustApprove h.stake || 4*h.approvingOwners > 3*h.eligibleOwners)
def countBallot280G (s : ParachuteApproval) (tradable : Bool) (change : Date) : Severance.Ballot :=
  let voters := s.shareholders.filter (fun v => v.votes > 0)
  let independent := voters.filter (!·.excludedUnder318AndQ7)
  let eligible := if independent.isEmpty then voters else independent
  let count := fun (vs : List ShareVote) => (vs.map (·.votes)).sum
  let timely := s.recordDay.stamp ≤ change.stamp && change.stamp ≤ (ISO.afterMonths s.recordDay 6).stamp
  ⟨!tradable,timely && s.bindingSeparateVoteAndChangeIndependent,count (eligible.filter effectiveApproval),
    count eligible,s.allMaterialFactsDisclosedToEveryEligibleHolderBeforeVote⟩
def validVoteExempts (change : Date) (firm : ChangedFirm) (impairsPreferred : Bool) (s : ParachuteApproval) :=
  validApproval280G s &&
    Severance.exemptVote (countBallot280G s (!private280G firm impairsPreferred) change)

def votingOnAward (approve : Nat) : ParachuteApproval :=
  ⟨⟨2025,6,30⟩,[⟨1000,true,true,none⟩,⟨approve,true,false,none⟩,⟨8000-approve,false,false,none⟩],true,true⟩
def twoEquityClasses : ChangedFirm :=
  {memberBefore := ⟨true,false,2,[⟨.individual false,1,true⟩,⟨.individual true,2,true⟩]⟩}
theorem exclude_interested_votes_unless_everyone :
    let d := (saleToOutside 51).day
    let ballot := validVoteExempts d twoEquityClasses false
    ballot (votingOnAward 6000) = false ∧ ballot (votingOnAward 6001) = true ∧
    ballot {votingOnAward 6000 with shareholders := [⟨8000,true,true,none⟩]} = true ∧
    small280G d {twoEquityClasses.memberBefore with stockClassesExcludingVotesAndStraightDebt := 1} = true :=
  by decide +kernel
theorem entity_thresholds_are_different :
    let test := fun st => (private280G {twoEquityClasses with publicEntities := [st]} false,ownersMustApprove st)
    test ⟨100,301,9000⟩ = (true,false) ∧
    test ⟨100,300,10000⟩ = (false,false) ∧
    test ⟨100,300,9999⟩ = (false,true) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
