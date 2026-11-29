import TaxLaw.AssessmentTexts
namespace TaxLaw.Assess
open Lean
structure Portion where
  presumption : Residency.Presumption
  segment : Leg
  deriving Repr,ToJson,FromJson
def notHere (z : Portion) := (during z.presumption z.segment).map Bool.not
def Nonresident (z : Portion) (answer : Bool) :=
   if answer then
      (localStatus z.segment = some .safeHarbor ∨ localStatus z.segment = some .ordinaryNonresident) ∧
        (¬z.presumption.moreThanNineMonths ∨ z.presumption.satisfactoryTemporaryEvidence)
   else during z.presumption z.segment = some true
theorem by_complement (z : Portion) (v : Bool) : notHere z = some v ↔ Nonresident z v := by
   cases v <;> simp [notHere,Nonresident,Option.map_eq_some_iff,nonresident_during]
inductive EvidenceStatus where
  | presumedResident | overcome | noPresumptionFromThisSection
  deriving Repr,ToJson,DecidableEq
def evidenceOrder (x : Residency.Presumption) : EvidenceStatus :=
  if (Residency.presumed x).isSome then .presumedResident
  else if x.moreThanNineMonths then .overcome else .noPresumptionFromThisSection
def EvidenceRule (q : Residency.Presumption) : EvidenceStatus → Prop
  | .presumedResident => q.moreThanNineMonths ∧ ¬q.satisfactoryTemporaryEvidence
  | .overcome => q.moreThanNineMonths ∧ q.satisfactoryTemporaryEvidence
  | .noPresumptionFromThisSection => ¬q.moreThanNineMonths
theorem which_presumption (q : Residency.Presumption) (r : EvidenceStatus) :
    some (evidenceOrder q) = some r ↔ EvidenceRule q r := by
  cases r <;> unfold evidenceOrder EvidenceRule Residency.presumed California.Sourcing.presumedResident <;> grind

inductive Question where
  | title (facts : TitleFacts)
  | pair (facts : Paired)
  | pairCA (facts : Paired) (otherLaw : Bool)
  | divorce (facts : Former)
  | headCA (facts : TitleFacts) (otherLaw : Bool)
  | widow (facts : Surviving)
  | partner (facts : PartnerFacts)
  | table (facts : TableReading.Facts)
  | rates (facts : Taxable.StateQuery)
  | surcharge (facts : Imposition.StateTax)
  | levy (facts : LocalCharge)
  | split (facts : JointAmount)
  | restored (facts : Restore)
  | leg (facts : Leg)
  | nonresidency (facts : Portion)
  | yearHere (facts : YearHere)
  | presume (facts : Residency.Presumption)
  deriving Repr,ToJson,FromJson
inductive Reply where
  | title (v : TitleOrder)
  | married (v : Married)
  | useFormer (v : Bool)
  | head (v : StateHead)
  | surviving (v : Bool)
  | substitution (v : Substitution)
  | table (v : TableReading.Result)
  | rates (v : Taxable.StateReply)
  | surcharge (v : Option Imposition.StateEffect)
  | prohibited (v : Bool)
  | joint (v : Option JointTaxes)
  | restoration (v : RestorationOrder)
  | resident (v : Residency.Finding)
  | nonresident (v : Bool)
  | partYear (v : Bool)
  | presumption (v : EvidenceStatus)
  deriving Repr,ToJson
end TaxLaw.Assess
