import TaxLaw.LocalTaxAuthority
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure DistrictAgreement where
  ordinance : TaxOrdinance
  adoptedUnderPart16 : Bool
  allAdministrativeFunctions : Bool
  indemnityClause : Bool
  interestEscrowClause : Bool
  challengeToEntireTaxCommenced : Bool
  competentDecisionFinalNonappealable : Bool
  participantIsState : Bool
  helpedSecureLaw : Bool
  helpedEnactOrAdminister : Bool
  memberOfLegislatingDistrictBody : Bool
  deriving Repr, ToJson, FromJson
def districtEscrowRequired (q : DistrictAgreement) :=
  q.adoptedUnderPart16 && q.challengeToEntireTaxCommenced && !q.competentDecisionFinalNonappealable
def districtIndemnitor (q : DistrictAgreement) :=
  q.adoptedUnderPart16 && !q.participantIsState &&
    (q.helpedSecureLaw || q.helpedEnactOrAdminister || q.memberOfLegislatingDistrictBody)
def districtContractRows (src : String) (q : DistrictAgreement) : Plan Effect :=
  let o := q.ordinance
  let enacted := q.adoptedUnderPart16
  let day := districtOperational o
  let compliant := q.allAdministrativeFunctions && q.indemnityClause && q.interestEscrowClause
  let rows := if src == "7262.2" then
    [directRow enacted "Regardless of enactment date, incorporate by reference all required provisions of §§7261 and 7262, including later amendments."]
   else if src == "7265" then
    [[clause (enacted && (districtStartFloor o).isSome) False (Effect.deadline ((districtStartFloor o).getD o.scheduledStart)),
      clause (enacted && !validDistrictStart o && !crossesCalendarAmendment o) False
        (.instruction "The selected date fails the quarter-start or strictly-more-than-110-days rule."),
      clause (enacted && day.isSome && compliant) False (.deadline (day.getD o.scheduledStart)),
      clause (enacted && o.election.year ≥ 2026) False (.instruction "Use the election date under the 2026 amendment."),
      clause (enacted && o.scheduledStart.year < 2026) False (.instruction "For this earlier start the former statute counts from adoption of the ordinance."),
      clause (enacted && crossesCalendarAmendment o) False
        (.review "The dates straddle SB 863 with differing quarters. The calculated floor satisfies both versions. Verify which governs an earlier start.")]]
   else
    [[clause enacted False (.instruction "Before operation, contract with the board for all administrative and operating functions. If late, contract nonetheless and begin next calendar quarter after execution."),
      clause (enacted && day.isSome && compliant) False (.deadline (day.getD o.scheduledStart)),
      clause (enacted && (day.isNone || !compliant)) False (.review "Verify start, signed administration agreement and mandatory clauses.")],
     directRow enacted "Require reimbursement of the board and hold it harmless for all costs, losses and refunds.",
     [clause enacted False (.instruction "Require interest-bearing escrow for a challenge to the whole tax. Any interested person may enforce by mandate."),
      clause (districtEscrowRequired q) False (.instruction "Escrow proceeds until a competent court's final, nonappealable resolution.")],
     directRow (districtIndemnitor q) "District is entitled to indemnity for all costs, losses or refunds from this participating entity."]
  ⟨src,rows⟩
def escrowedTax : DistrictAgreement :=
  ⟨davisMeasure,true,true,true,true,true,false,false,false,false,true⟩
def districtCalendarExample : DistrictAgreement :=
  {escrowedTax with ordinance := {(summerDistrict 2026) with scheduledStart := ⟨2026,10,1⟩}}

structure DistrictValidation where
  part : String
  ordinanceBondsOrRelatedProceeding : Bool
  solelyChallengesTaxValidity : Bool
  voterApproval : Date
  daysInEnablingLaw : Option Nat
  earliestAction : Option Date
  ccp860Procedure : Bool
  stateParty : Bool
  asOf : Date
  courtClosures : Option (List Date)
  deriving Repr, ToJson, FromJson
def taxValidationLimit (q : DistrictValidation) : Option Date := do
  guard (["1.6","1.7"].contains q.part && q.ordinanceBondsOrRelatedProceeding && q.solelyChallengesTaxValidity &&
    q.asOf.valid && q.voterApproval.valid && q.voterApproval.stamp ≤ q.asOf.stamp &&
    q.earliestAction.all (fun f => f.valid && f.stamp ≥ q.voterApproval.stamp))
  withClosures (plusDays (max 60 (q.daysInEnablingLaw.getD 60)) q.voterApproval) q.courtClosures
def filedValidationTimely (q : DistrictValidation) :=
  (taxValidationLimit q).any (fun d => q.earliestAction.any (fun f => f.stamp ≤ min d.stamp q.asOf.stamp))
def taxIncontestable (q : DistrictValidation) :=
  (taxValidationLimit q).any (fun d => d.stamp < q.asOf.stamp) && !filedValidationTimely q
def districtValidationRows (src : String) (q : DistrictValidation) : Plan Effect :=
  let d := taxValidationLimit q
  let filed := filedValidationTimely q
  ⟨src,[[clause d.isSome False (.instruction "Challenge solely to district tax validity proceeds under CCP Chapter 9, §860 et seq. Exclude the state as a party."),
     clause d.isSome False (.deadline (d.getD q.asOf)),
     clause (filed && q.ccp860Procedure && !q.stateParty) False (.instruction "A procedurally conforming challenge was timely filed."),
     clause (filed && (!q.ccp860Procedure || q.stateParty)) False (.review "Determine the effect of defects in the timely action."),
     clause (taxIncontestable q) False (.instruction "The tax, bonds, enactment, approval and all related proceedings are valid and incontestable.")]]⟩
def validationAfterWeekend : DistrictValidation :=
  ⟨"1.6",true,true,⟨2024,11,5⟩,none,some ⟨2025,1,6⟩,true,false,⟨2025,2,1⟩,some []⟩
theorem district_validation_and_escrow :
    filedValidationTimely validationAfterWeekend ∧ !taxIncontestable validationAfterWeekend ∧
    taxIncontestable {validationAfterWeekend with earliestAction := some ⟨2025,1,7⟩} ∧
    !taxIncontestable {validationAfterWeekend with earliestAction := some ⟨2025,1,7⟩,daysInEnablingLaw := some 90} ∧
    districtEscrowRequired escrowedTax ∧ !districtEscrowRequired {escrowedTax with challengeToEntireTaxCommenced := false} ∧
    districtIndemnitor escrowedTax ∧ !districtIndemnitor {escrowedTax with participantIsState := true} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
