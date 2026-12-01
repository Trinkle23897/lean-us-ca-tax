import TaxLaw.ReviewFederalBasics
import TaxLaw.ReviewFederalInversions

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open Elections (Holding affiliatedShares)
open CompanyGroupLaw (sharesOK)

/-- Ownership allocations for §1.7874-6(d) reflect §§701–777.
    Group value is measured after that attribution. -/
structure PartnershipBlock where
  stockHeld : Nat
  partnerShare : Markets.Fraction
  affiliatedGroupValue : Markets.Fraction
  deriving Repr, ToJson, FromJson

def partnershipJoins (q : PartnershipBlock) :=
  q.affiliatedGroupValue.valid && 2*q.affiliatedGroupValue.owned > q.affiliatedGroupValue.total

def partnershipStock : Rule :=
  rule (fun p : Option PartnershipBlock =>
    [give (.duty "Treasury prevents circumvention through related persons, pass-through entities and other intermediaries")] ++
    withFact "Stock and subchapter K allocation to this partner, and group value after attribution"
      (p.filter (fun q => q.partnerShare.valid && q.affiliatedGroupValue.valid)) fun q =>
      [give (.ratio (q.stockHeld*q.partnerShare.owned) q.partnerShare.total),
       test "Partnership treated as member corporation under §1.7874-6(d)(2)" (partnershipJoins q)])
    (some ⟨700,⟨2,5⟩,⟨3,5⟩⟩)

theorem intermediate_partnership_threshold (p : PartnershipBlock) :
    partnershipJoins {p with affiliatedGroupValue := ⟨50,100⟩} = false ∧
    partnershipJoins {p with affiliatedGroupValue := ⟨51,100⟩} = true := by
  simp [partnershipJoins, Markets.Fraction.valid]

/-- IDs refer to corporations or attributed holders. The two parented groups
    are affiliated groups. After-EAG data uses the expanded threshold.
    The counterfactual omits only the related nonissuance transfers specified
    in §1.7874-6(c)(2)(ii)(B). -/
structure TransferGroups where
  transferor : Nat
  successorIfAny : Option Nat
  target : Nat
  acquirer : Nat
  holdersAfter : List Nat
  parentUsBefore : Bool
  membersBefore : List Nat
  parentUsAfter : Bool
  parentAfter : Nat
  membersAfter : List Nat
  newParentJoinedPriorGroupOnFormationInRelatedTransaction : Bool
  eagAfter : List Nat
  eagIgnoringSpecifiedTransfers : List Nat
  deriving Repr, ToJson, FromJson

def continuingGroup (x : TransferGroups) :=
  x.membersBefore.contains x.transferor &&
    if x.parentUsBefore then
      x.parentUsAfter && x.membersAfter.contains x.parentAfter &&
      x.membersAfter.contains (x.successorIfAny.getD x.transferor) &&
      x.membersAfter.contains x.acquirer && x.holdersAfter.all x.membersAfter.contains &&
      (x.membersBefore.contains x.parentAfter || x.newParentJoinedPriorGroupOnFormationInRelatedTransaction)
    else x.membersBefore.contains x.target &&
      (x.eagAfter.contains x.transferor || x.eagIgnoringSpecifiedTransfers.contains x.transferor)

def lostControl (hs : List Holding) :=
  !hs.isEmpty && hs.all (fun h => 2*h.votes.owned ≤ h.votes.total && 2*h.value.owned ≤ h.value.total)

/-- Relative fair market values at the time of transfer of same-term shares.
    Before and after common-parent holdings for internal restructuring reflect
    §1.7874-1(c)(2)(iii) in a foreign-parented transfer. -/
structure TransferredStock where
  groups : TransferGroups
  blockValue : Nat
  receivedByReasonOfDomesticOwnership : Nat
  transferredValue : Nat
  commonParentInDomesticBefore : Holding
  commonParentInAcquirerAfter : Holding
  formerOwnersInEachEagMemberAfter : List Holding
  deriving Repr, ToJson, FromJson

def restoredDenominator (x : TransferredStock) :=
  (affiliatedShares x.commonParentInDomesticBefore && affiliatedShares x.commonParentInAcquirerAfter) ||
    lostControl x.formerOwnersInEachEagMemberAfter

/-- Numerator and denominator contributions scaled by the fungible block value.
    These are the §1.7874-6 effects before other exclusion rules. -/
def blockContributions (x : TransferredStock) : Nat × Nat :=
  let tagged := x.receivedByReasonOfDomesticOwnership * x.transferredValue
  if continuingGroup x.groups then (0, if restoredDenominator x then tagged else 0)
  else (tagged,tagged)

def transferEffects (x : TransferredStock) : Findings :=
  if x.blockValue == 0 || x.receivedByReasonOfDomesticOwnership > x.blockValue ||
      x.transferredValue > x.blockValue || x.groups.holdersAfter.isEmpty ||
      !sharesOK x.commonParentInDomesticBefore || !sharesOK x.commonParentInAcquirerAfter ||
      x.formerOwnersInEachEagMemberAfter.isEmpty || !x.formerOwnersInEachEagMemberAfter.all sharesOK then
    [give (.missing "Complete transfer, membership and before/after ownership records")]
  else
    let (n,d) := blockContributions x
    [test "Transferred stock treated as held by EAG" (continuingGroup x.groups),
     give (.ratio n x.blockValue),give (.ratio d x.blockValue),
     give (.reference "26 CFR 1.7874-1(d)(1) overriding denominator exclusions")]

def transferGroupExample : TransferGroups :=
  ⟨1,none,2,3,[4],false,[1,2],false,3,[3],false,[3],[1,3]⟩

def transferExample : TransferredStock :=
  ⟨transferGroupExample,100,60,40,⟨⟨1,1⟩,⟨1,1⟩⟩,⟨⟨5,7⟩,⟨5,7⟩⟩,[⟨⟨3,7⟩,⟨3,7⟩⟩]⟩

def acquisitionTransfer : Rule :=
  rule (fun p : Option TransferredStock =>
    [give (.duty "Treasury prevents avoidance including arrangements to change related-person or expanded-group status"),
     give (.duty "Trace acquirer stock received by reason of domestic ownership through subsequent transfers")] ++
    withFact "Former corporate holder's related transfer, fungible shares and applicable group memberships"
      p transferEffects)
    (some transferExample)

theorem status_after_related_transfer :
    blockContributions transferExample = (0,2400) ∧
    blockContributions {transferExample with
      groups := {transferGroupExample with eagIgnoringSpecifiedTransfers := [3]}} = (2400,2400) ∧
    blockContributions {transferExample with
      formerOwnersInEachEagMemberAfter := [⟨⟨51,100⟩,⟨1,2⟩⟩]} = (0,0) :=
  by decide +kernel

end TaxLaw.ReviewFederal
