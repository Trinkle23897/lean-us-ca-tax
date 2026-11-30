import TaxLaw.ItemsForSpousalRelief
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (Claim Asset LiabilityShare)

structure Innocence where
  jointReturn : Bool
  figuresWithout6662A : Sanctions.TaxFigures
  understatementCausedByOthersErroneousItems : Nat
  signedWithoutKnowledgeOrReasonForCents : Nat
  inequitableOnAllFacts : Bool
  electedBInForm : Bool
  electedCInForm : Bool
  deficiencyAssertedByElection : Bool
  noLongerMarriedOrLegallySeparatedAtElection : Bool
  apartThroughout12MonthsEndingAtElection : Bool
  agencyProvedBothTransferredForFraud : Bool
  agencyProvedKnowledgeAtSignatureOfOthersItem : Bool
  applicantProvedDuressAtSignature : Bool
  election : Date
  firstCollectionAgainstApplicant : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson

structure EarlierProceeding where
  finalSameYearDecisionByCourtOrCABoard : Bool
  reliefQualificationAtIssue : Bool
  adjudicatorFoundMeaningfulParticipation : Bool
  revised19006bInDissolution : Bool
  deriving Repr, ToJson, FromJson

def conclusiveIssue (s : EarlierProceeding) :=
  s.finalSameYearDecisionByCourtOrCABoard &&
    (s.reliefQualificationAtIssue || s.adjudicatorFoundMeaningfulParticipation)

-- The request under (f) concerns the residual portion for which neither
-- other remedy is available. Expiration, after all suspensions, is a
-- legal finding. Limitation periods for paid and unpaid amounts differ.
structure ResidualLiability where
  cents : Nat
  paid : Bool
  requestedFInForm : Bool
  agencyGrantedF : Bool
  neitherBnorCAvailableForThisRemainder : Bool
  collection6502Open : Bool
  refundOrCreditClaimInTime : Bool
  californiaRequestInTime : Bool
  creditNotBarredByEnumeratedLaws : Bool
  deriving Repr, ToJson, FromJson

def equityTimely (ca : Bool) (f : ResidualLiability) :=
   if ca then f.californiaRequestInTime
   else if f.paid then f.refundOrCreditClaimInTime else f.collection6502Open

def electionEnd (s : Innocence) :=
   s.firstCollectionAgainstApplicant.bind (fun d => Returns.following (Procedure.months d 24) s.holidays)

def timelySpouse (s : Innocence) :=
  s.election.valid && (s.firstCollectionAgainstApplicant.isNone ||
    (s.firstCollectionAgainstApplicant.any California.Date.valid &&
      (electionEnd s).any (fun d => s.election.stamp ≤ d.stamp)))

structure JointDeficiency where
  applicant : Innocence
  earlier : EarlierProceeding
  equity : ResidualLiability
  ordinaryDeficiencyCents : Nat
  properAllocationProven : Bool
  items : List ApportionItem
  firstNoticeOrReviewLetter : Option Date
  assets : List AssetReceived
  deriving Repr, ToJson, FromJson

def shareDue (ca : Bool) (q : JointDeficiency) :=
  applicantShare ca q.ordinaryDeficiencyCents q.properAllocationProven q.items

def convertedAssets (q : JointDeficiency) : List Asset :=
    q.assets.map (receivedAsset q.firstNoticeOrReviewLetter)

def defense (ca : Bool) (q : JointDeficiency) : Claim :=
  let s := q.applicant
  let f := q.equity
  -- The two dates have already been compared, with §7503 or state
  -- extensions. Supply elections only after this calendar test.
  ⟨s.jointReturn,min (Sanctions.understated s.figuresWithout6662A) s.understatementCausedByOthersErroneousItems,
    s.signedWithoutKnowledgeOrReasonForCents,s.inequitableOnAllFacts,
    s.electedBInForm && timelySpouse s,s.electedCInForm && timelySpouse s,
    s.election,none,s.deficiencyAssertedByElection,s.noLongerMarriedOrLegallySeparatedAtElection,
    s.apartThroughout12MonthsEndingAtElection,s.agencyProvedBothTransferredForFraud,
    s.agencyProvedKnowledgeAtSignatureOfOthersItem,s.applicantProvedDuressAtSignature,
    f.creditNotBarredByEnumeratedLaws,conclusiveIssue q.earlier,q.earlier.revised19006bInDissolution,
    f.requestedFInForm && f.cents>0 && f.neitherBnorCAvailableForThisRemainder && equityTimely ca f⟩

def spouseRemedy (ca : Bool) (q : JointDeficiency) :=
  Returns.relief ca (defense ca q) (shareDue ca q) (convertedAssets q)

def amountAdded (q : JointDeficiency) :=
  (((convertedAssets q).filter Returns.disqualified).map Asset.value).sum

theorem relief_b_bounded (ca : Bool) (q : JointDeficiency) :
   (spouseRemedy ca q).mandatoryBPlusAttributableAmounts ≤ Sanctions.understated q.applicant.figuresWithout6662A ∧
   (spouseRemedy ca q).mandatoryBPlusAttributableAmounts ≤ q.applicant.signedWithoutKnowledgeOrReasonForCents := by
  have main (x : Claim) :
      (Returns.relief ca x (shareDue ca q) (convertedAssets q)).mandatoryBPlusAttributableAmounts ≤
      x.otherPartyErroneousUnderstatement := by
        simp [Returns.relief]; split <;> omega
  exact ⟨Nat.le_trans (main (defense ca q)) (Nat.min_le_left ..),
     (Returns.no_refund_from_c ca (defense ca q) _ _).2⟩

theorem exact_increased_share (ca : Bool) (q : JointDeficiency) (n d : Nat)
   (valid : Returns.limitC ca (defense ca q)) (alloc : Returns.portion (shareDue ca q) = some (n,d)) :
   (spouseRemedy ca q).capC = some (n + amountAdded q*d,d) := by
  simp [spouseRemedy,Returns.relief,amountAdded,valid,alloc]

-- Treas. Reg. §1.6015-3(c)(3)(i), and §18533(g)(2) for a compatible
-- regulation. Asset values are fair market values on the transfer dates.
def entireDeficiency (ca : Bool) (q : JointDeficiency) :=
    q.ordinaryDeficiencyCents + ((q.items.filter (fun i =>
       directAdjustment ca i.kind)).map ApportionItem.totalCents).sum

def effectiveLimit (ca : Bool) (q : JointDeficiency) :=
   (spouseRemedy ca q).capC.map (fun (n,d) => (min n (entireDeficiency ca q*d),d))

theorem cap_is_bounded (ca : Bool) (q : JointDeficiency) (n d : Nat)
   (h : effectiveLimit ca q = some (n,d)) : n ≤ entireDeficiency ca q * d := by
  simp only [effectiveLimit,Option.map_eq_some_iff] at h
  obtain ⟨⟨amount,units⟩,_,same⟩ := h
  cases same; exact Nat.min_le_right ..

theorem duress_is_specific (ca : Bool) (q : JointDeficiency)
   (fraud : q.applicant.agencyProvedBothTransferredForFraud) :
   (spouseRemedy ca q).capC = none := by
  simp [spouseRemedy,Returns.relief,Returns.limitC,defense,fraud]

theorem equity_distinct_clocks (x : ResidualLiability) :
   equityTimely false {x with paid:=true} = x.refundOrCreditClaimInTime ∧
   equityTimely false {x with paid:=false} = x.collection6502Open ∧
   equityTimely true x = x.californiaRequestInTime := ⟨rfl,rfl,rfl⟩

inductive ReliefAction where
 | guidance (rule : String)
 | bTaxAndAttributableCharges (taxCents : Nat)
 | cMaximumCents (fraction : Nat × Nat)
 | addDisqualifiedCents (cents : Nat)
 | allocatedCents (fraction : Nat × Nat)
 | mayGrantEquityCents (cents : Nat)
 | equitableGrantCents (cents : Nat)
 | dayNumber (purpose : String) (ordinal : Nat)
 | suspendedDays (number : Nat)
 deriving DecidableEq, Repr, ToJson

abbrev ReliefRows := List (List (Norm ReliefAction))
def guide (c x : Prop) [Decidable c] [Decidable x] (law : String) := clause c x (.guidance law : ReliefAction)

def spouseExample (day : Nat) : JointDeficiency :=
  let s : Innocence :=
    ⟨true,⟨850000,600000,0,0⟩,170000,100000,true,true,true,true,true,false,false,
      false,false,⟨2027,2,18⟩,some ⟨2026,11,12⟩,[]⟩
  ⟨s,⟨false,false,false,false⟩,⟨0,false,false,false,false,true,false,true,true⟩,
   200000,true,splitExpenses,some ⟨2026,8,10⟩,[transferOn day]⟩

theorem one_day_changes_cap :
   (spouseRemedy false (spouseExample 11)).mandatoryBPlusAttributableAmounts=100000 ∧
   (spouseRemedy true (spouseExample 10)).capC = some (110000000000,1000000) ∧
   (spouseRemedy true (spouseExample 11)).capC = some (155000000000,1000000) ∧
   (spouseRemedy false (spouseExample 11)).creditRefundFromC=false := by decide +kernel
end TaxLaw.CodeConstructionLaw
