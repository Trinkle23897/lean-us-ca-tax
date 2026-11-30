import TaxLaw.ElectionForSpouseRelief
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (Claim)

def separateAtClaim (q : JointDeficiency) :=
  q.applicant.noLongerMarriedOrLegallySeparatedAtElection ||
    q.applicant.apartThroughout12MonthsEndingAtElection

def reliableTransfers (q : JointDeficiency) :=
  (q.firstNoticeOrReviewLetter.isNone || q.firstNoticeOrReviewLetter.any California.Date.valid) &&
      q.assets.all (fun t => t.dateTransferred.valid)

def jointReliefRows (ca : Bool) (q : JointDeficiency) : ReliefRows :=
   let s := defense ca q
   let r := spouseRemedy ca q
   let joint := s.filedJoint
   let barred := Returns.precluded ca s
   let extent := s.otherPartyErroneousUnderstatement
   let innocent := extent ≤ s.noKnowledgeOrReasonPortion
   let sought := joint && s.electedC
   let cap := effectiveLimit ca q
   let transfer := q.assets.any AssetReceived.propertyOrRightFromJointFiler
   let excepted := fun (a : AssetReceived) => a.pursuantToDecreeOrIncidentWriting ||
                    a.avoidancePrincipalPurposeFinding == some false
   let recent := fun (a : AssetReceived) => a.propertyOrRightFromJointFiler &&
                    presumedRecent q.firstNoticeOrReviewLetter a
   [[guide joint barred (if ca then "Exceptions to §19006(a) and first sentence of (b) apply."
                           else "Exceptions to §6013(d)(3) apply.")],
    [guide joint False "May seek traditional relief."],
    [guide (joint ∧ separateAtClaim q) False "May also elect allocation of deficiency under (c)."],
    [guide True False "Determine relief without community property rules."],
    [guide (joint ∧ s.electedB) False "Use procedures of the taxing authority for (b)."],
    [guide joint False "Joint return condition met."],
    [guide (extent>0) False "Understatement attributable to the other filer's erroneous items."],
    [guide (extent>0 ∧ innocent) False "Lack of actual and constructive knowledge established on signing."],
    [guide s.inequitable False "Inequitable to collect the attributable deficiency."],
    [guide q.applicant.electedBInForm (¬timelySpouse q.applicant) "Valid two-year (b) election."],
    [clause (s.electedB ∧ extent>0 ∧ innocent ∧ s.inequitable) barred
       (.bTaxAndAttributableCharges r.mandatoryBPlusAttributableAmounts)],
    [clause (s.electedB ∧ ¬innocent ∧ 0<s.noKnowledgeOrReasonPortion ∧ s.inequitable) barred
       (.bTaxAndAttributableCharges r.mandatoryBPlusAttributableAmounts)],
    [guide True False "Understatement is measured under IRC §6662(d)(2)(A)."],
    [clause (sought ∧ cap.isSome) (¬reliableTransfers q)
       (.cMaximumCents (cap.getD (0,1))),
     guide (Returns.limitC ca s ∧ (cap.isNone ∨ ¬reliableTransfers q)) False
       "Resolve the allocation or transfer dates to determine the limit."],
    [guide sought False "Applicant must prove the allocation. The agency must prove fraud or actual knowledge."],
    [guide (joint ∧ separateAtClaim q) False "Relationship or household condition for (c) satisfied."],
    [guide s.noLongerMarriedOrLegallySeparated False "Divorced, widowed, or legally separated at election."],
    [guide s.differentHouseholdsAllPrior12Months False "No common household in the 12 months ending at election."],
    [guide (joint ∧ s.agencyProvedFraudulentScheme) False
       "Both elections under (c) invalid. Apply the ordinary joint liability rules."],
    [guide q.applicant.electedCInForm (¬timelySpouse q.applicant ∨ (¬ca ∧ ¬s.assertedByElection))
       "Timely election under (c)."],
    [guide (sought ∧ s.agencyProvedActualKnowledgeOfOtherItem) s.provedDuress
       "Election cannot remove this known portion."],
    [clause (cap.isSome ∧ reliableTransfers q) False (.addDisqualifiedCents (amountAdded q))],
    [guide (sought ∧ transfer) False "Test transfers for (c)(4)."],
    [guide ((convertedAssets q).any Returns.disqualified) False "Count property or a right transferred primarily to avoid tax or payment."],
    [guide (q.assets.any recent) (¬q.assets.any (fun a => recent a && !excepted a))
       (if ca then "Presume avoidance after the one-year lookback from first notice of proposed assessment."
        else "Presume avoidance after the one-year lookback from the first proposed deficiency allowing Appeals review.")],
    [guide (q.assets.any (fun a => recent a && excepted a)) False
       "For that transfer remove the presumption on a dissolution instrument or proof of another purpose."]]

def allocationRows (ca : Bool) (q : JointDeficiency) : ReliefRows :=
  let credit := q.items.any (·.kind == .disallowedCredit)
  let specialTax := q.items.any (fun i => i.kind  !=  .disallowedCredit && directAdjustment ca i.kind)
  let ratio := Returns.portion (shareDue ca q)
  let apply := Returns.limitC ca (defense ca q)
  let separate := fun (i : ApportionItem) => !jointRecomputation ca i && i.basis  !=  .childLiabilityIncludedOnReturn
  let assign := guide (credit ∨ specialTax) False
       "Charge each separately assigned portion directly and exclude it from the ratio."
  let tax := guide specialTax False (if ca then "Other return tax outside §§17041 and 17062."
                                       else "Other return tax outside §§1 and 55.")
  [[guide apply False "Determine the share of deficiency under (c)."],
   [clause (apply ∧ ratio.isSome) False (.allocatedCents (ratio.getD (0,1)))],
   [guide (credit ∨ specialTax) False "Consider disallowed credits and other return taxes separately."],
   [guide credit False "A disallowed credit is covered."]] ++
  (if ca then [[tax,assign]] else [[tax],[assign]]) ++
  [[guide (¬q.items.isEmpty) False "Allocate items between the two individuals."],
   [guide (q.items.any separate) False "Start with the allocations on separate returns."],
   [guide (q.items.any (fun i => separate i && (i.shiftBenefitToOther>0 || i.shiftBenefitToMe>0))) False
     "Reassign to the other spouse to the extent of that spouse's benefit under agency rules."],
   [guide (q.items.any (fun i => separate i && i.agencyAssignedOnProofOfFraud.isSome)) False
     "Authority may depart from separate-return allocation on proof that fraud warrants it."],
   [guide (q.items.any (jointRecomputation ca)) False (if ca then
      "Disregard complete separate-status denial of deduction or credit. Use joint computation and proper allocation."
      else "Use joint computation then proper allocation for complete separate-status denial and §86.")],
   [guide (q.items.any (·.basis == .childLiabilityIncludedOnReturn)) False
        "Remove child liability from separate computations and allocate it appropriately."]]

def refundSpouseRows (ca : Bool) (q : JointDeficiency) : ReliefRows :=
   let r := spouseRemedy ca q
   let grant := r.mandatoryBPlusAttributableAmounts>0 || (r.equitableFDiscretionPossible && q.equity.agencyGrantedF)
   let x := q.earlier
   [[guide grant (¬q.equity.creditNotBarredByEnumeratedLaws) (if ca then
        "Allow resulting credit or refund subject to §19306 and Article 6 beginning with §19441."
        else "Allow resulting credit or refund subject to §§6511,6512(b),7121 and 7122.")],
    [guide x.finalSameYearDecisionByCourtOrCABoard (¬conclusiveIssue x)
          "Prior same-year decision is conclusive on relief.",
     guide (x.finalSameYearDecisionByCourtOrCABoard ∧ ¬x.reliefQualificationAtIssue)
       x.adjudicatorFoundMeaningfulParticipation "Qualification remains open. Other resolved issues remain conclusive."],
    [guide q.applicant.electedCInForm False "Election under (c) creates no credit or refund."]]

def discretionaryRemedy (ca : Bool) (q : JointDeficiency) :=
  let f := q.equity
  let can := (spouseRemedy ca q).equitableFDiscretionPossible
  [clause can False (.mayGrantEquityCents f.cents : ReliefAction),
   clause (can ∧ f.agencyGrantedF) False (.equitableGrantCents f.cents)]
end TaxLaw.CodeConstructionLaw
