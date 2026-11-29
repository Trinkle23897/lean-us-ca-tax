import TaxLaw.RefundDefendants
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
inductive SubjectTax where
  | income | estate | gift | chapter41To44 | outside
  deriving DecidableEq,Repr,ToJson,FromJson
-- The kind also applies to a penalty relating to the same tax.
structure NoticeDeficiency where
  taxOrRelatedPenalty : SubjectTax
  taxpayerSuit : Bool
  tribunal : Tribunal
  officerCaseInSubsectionC : Bool
  filedOrPendingBeforeEnactment : Bool
  secretaryMailedDeficiencyForSameTaxBeforeHearing : Bool
  noticeSent : Date
  petitionLastDay : Date
  filedTaxCourtPetition : Bool
  subjectMatterInRefundSuit : List Nat
  jurisdictionAcquiredInTaxCourt : List Nat
  asOf : Date
  ordinaryPleadingTimeExpired : Bool
  counterclaimOrInterventionRaisesIssues : Bool
  intentToEvadeFraudIssue : Bool
  deriving Repr,ToJson,FromJson
def staysCase (x : NoticeDeficiency) :=
  x.taxpayerSuit && x.tribunal != .other && x.taxOrRelatedPenalty != .outside &&
    x.secretaryMailedDeficiencyForSameTaxBeforeHearing &&
    (!x.filedOrPendingBeforeEnactment || x.taxOrRelatedPenalty == .chapter41To44)
def stayEnds (x : NoticeDeficiency) := California.Statute.plusDays 60 x.petitionLastDay
def duringStay (x : NoticeDeficiency) :=
  staysCase x && x.noticeSent.stamp ≤ x.asOf.stamp && x.asOf.stamp ≤ (stayEnds x).stamp
def usPleading (x : NoticeDeficiency) := duringStay x && !x.filedTaxCourtPetition
def movedQuestions (x : NoticeDeficiency) :=
  if staysCase x && x.filedTaxCourtPetition then
    x.subjectMatterInRefundSuit.filter x.jurisdictionAcquiredInTaxCourt.contains else []
theorem jurisdiction_to_extent (x : NoticeDeficiency) (i : Nat) :
    i ∈ movedQuestions x ↔ staysCase x ∧ x.filedTaxCourtPetition ∧
     i ∈ x.subjectMatterInRefundSuit ∧ i ∈ x.jurisdictionAcquiredInTaxCourt := by
  unfold movedQuestions; split <;> simp_all
inductive StayRelief where
  | noStay
  | affected (throughDay : Date) (stayedNow : Bool) (jurisdictionLost : List Nat)
      (mayCounterclaimIfNoPetition mayInterveneIfNoPetition taxpayerHasBurdenHere : Bool)
  deriving DecidableEq,Repr,ToJson
def deficiencyDates (x : NoticeDeficiency) :=
  x.noticeSent.valid && x.petitionLastDay.valid && x.asOf.valid &&
  x.noticeSent.stamp ≤ x.petitionLastDay.stamp && x.noticeSent.stamp ≤ x.asOf.stamp
def stayOrder (x : NoticeDeficiency) : Option StayRelief :=
  if !staysCase x then some .noStay else if deficiencyDates x then
    some (.affected (stayEnds x) (duringStay x) (movedQuestions x)
      (usPleading x && !x.officerCaseInSubsectionC) (usPleading x && x.officerCaseInSubsectionC)
      (x.counterclaimOrInterventionRaisesIssues && !x.intentToEvadeFraudIssue))
  else none
def DeficiencyTerms (x : NoticeDeficiency) : StayRelief → Prop
  | .noStay => ¬staysCase x
  | .affected d now topics counter intervene burden =>
     staysCase x ∧ deficiencyDates x ∧ d = California.Statute.plusDays 60 x.petitionLastDay ∧
       (now ↔ x.noticeSent.stamp ≤ x.asOf.stamp ∧ x.asOf.stamp ≤ d.stamp) ∧
       topics = movedQuestions x ∧
       (counter ↔ now ∧ ¬x.filedTaxCourtPetition ∧ ¬x.officerCaseInSubsectionC) ∧
       (intervene ↔ now ∧ ¬x.filedTaxCourtPetition ∧ x.officerCaseInSubsectionC) ∧
       (burden ↔ x.counterclaimOrInterventionRaisesIssues ∧ ¬x.intentToEvadeFraudIssue)
theorem stay_action (x : NoticeDeficiency) (v : StayRelief) :
    stayOrder x = some v ↔ DeficiencyTerms x v := by
  cases a : staysCase x <;> cases b : deficiencyDates x <;> cases v <;>
    simp [stayOrder,DeficiencyTerms,usPleading,duringStay,stayEnds,a,b] <;> grind
theorem expired_pleading (x : NoticeDeficiency) (expired : Bool) :
    stayOrder {x with ordinaryPleadingTimeExpired:=expired} = stayOrder x := rfl
end TaxLaw.LiteralLaw
