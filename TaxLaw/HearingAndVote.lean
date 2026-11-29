import TaxLaw.AcquiringStructures
namespace TaxLaw.BondLaw
open Lean
inductive Representative where
 | electedBody | electedChief | electedChiefStateLegal | electedDesignatedByChiefOrStateLaw
 | vacancyInQualifyingOffice (appointedByChief legislativeBodyExists confirmed stillInTerm : Bool)
 | noRepresentative (derivesAuthority nextHigherWithRepresentative : Bool)
 | other
 deriving Repr,DecidableEq,FromJson,ToJson
def elected : Representative → Bool
 | .vacancyInQualifyingOffice a l c t => a && (!l || c) && t
 | .noRepresentative d h => d && h
 | .other => false
 | _ => true
structure Vote where
 authority : Representative
 representativeApprovedFollowingPublicHearing : Bool
 hearingFollowedReasonablePublicNotice : Bool
 votersApprovedInReferendum : Bool
 deriving Repr,FromJson,ToJson
def validVote (x : Vote) :=
 x.votersApprovedInReferendum ||
 (x.representativeApprovedFollowingPublicHearing && x.hearingFollowedReasonablePublicNotice && elected x.authority)
def MayRepresent : Representative → Prop
 | .other=>False
 | .noRepresentative d h=> d ∧ h
 | .vacancyInQualifyingOffice a l c t=> a ∧ t ∧ (l → c)
 | _=> True
theorem public_process (x : Vote) (v : Bool) :
 some (validVote x)=some v ↔
 (v ↔ x.votersApprovedInReferendum ∨ (MayRepresent x.authority ∧
 x.hearingFollowedReasonablePublicNotice ∧ x.representativeApprovedFollowingPublicHearing)) := by
 unfold validVote
 cases x.authority <;>simp [elected,MayRepresent,ExclusionLaw.sameAnswer v] <;>grind
structure PublicVote where
 issuingOrOnBehalf : List Vote
 hostGroupsWithinStateCoveringSameEntireArea : List (List Vote)
 ownerOperatorAirportOrHighSpeedRailIssuer : Bool
 issuedUnderPlanWithRequisiteApprovals : Bool
 allOrSubstantiallyAllFinanceFacilityOrRefundUnderPlan : Bool
 firstIssueInPlan : California.Date
 issued : California.Date
 refundsApprovedBond : Bool
 advancesRefund : Bool
 averageMaturityNoLater : Bool
 deriving Repr,FromJson,ToJson
def renewedVote (x : PublicVote) :=
 x.refundsApprovedBond && !x.advancesRefund && x.averageMaturityNoLater
def planVote (x : PublicVote) :=
 x.issuedUnderPlanWithRequisiteApprovals && x.allOrSubstantiallyAllFinanceFacilityOrRefundUnderPlan &&
 x.firstIssueInPlan.stamp≤x.issued.stamp && x.issued.stamp≤(ISO.afterMonths x.firstIssueInPlan 36).stamp
def approved147 (x : PublicVote) :=
 renewedVote x || planVote x ||
 (x.issuingOrOnBehalf.any validVote && (x.ownerOperatorAirportOrHighSpeedRailIssuer ||
   x.hostGroupsWithinStateCoveringSameEntireArea.all (fun group=>group.any validVote)))
theorem issuer_and_every_area (x : PublicVote) (v : Bool) :
 some (approved147 x)=some v ↔
 (v ↔ (x.refundsApprovedBond ∧ ¬x.advancesRefund ∧ x.averageMaturityNoLater) ∨
 (x.issuedUnderPlanWithRequisiteApprovals ∧ x.firstIssueInPlan.stamp≤x.issued.stamp ∧
 x.issued.stamp≤(ISO.afterMonths x.firstIssueInPlan 36).stamp ∧ x.allOrSubstantiallyAllFinanceFacilityOrRefundUnderPlan) ∨
 ((∃ a∈x.issuingOrOnBehalf, validVote a) ∧ (¬x.ownerOperatorAirportOrHighSpeedRailIssuer →
   ∀ g∈x.hostGroupsWithinStateCoveringSameEntireArea, ∃ u∈g, validVote u))) := by
 simp [approved147,renewedVote,planVote,ExclusionLaw.sameAnswer v];grind
inductive OnBehalf where
 | department150e (contractingUnit : String)
 | scholarship150d (distinctRequestsWithinState : List String) (state : String)
 deriving Repr,FromJson,ToJson
def publicSponsors : OnBehalf → List String
 | .department150e a => [a]
 | .scholarship150d requests s=>if requests.length≥2 then requests++[s] else requests
theorem state_as_possible_alternative (x : OnBehalf) (v : List String) :
 some (publicSponsors x)=some v ↔ match x with
 | .department150e a=> v=[a]
 | .scholarship150d l s=>if l.length≤1 then v=l else v=l++[s] := by
 cases x <;>simp [publicSponsors] <;>grind
def council (notice : Bool) : PublicVote :=
 let i:Vote:=⟨.electedBody,true,true,false⟩
 let j:Vote:=⟨.vacancyInQualifyingOffice true true true true,true,notice,false⟩
 ⟨[i],[[i,j],[j]],false,false,false,⟨2025,1,3⟩,⟨2025,1,8⟩,false,false,false⟩
end TaxLaw.BondLaw
