import TaxLaw.ReplacementRights
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
structure CountyFiling where
  purchaseOrCompletion : Date
  prescribedFormByOwner : Bool
  assessorInReceivingCounty : Bool
  filed : Date
 deriving Repr,ToJson,FromJson
def lastDay (q : CountyFiling) :=
 max 19960101 (ISO.afterMonths q.purchaseOrCompletion 36).stamp
def properOffice (q : CountyFiling) :=
 if q.filed.valid && q.purchaseOrCompletion.valid && (ISO.afterMonths q.purchaseOrCompletion 36).valid &&
     q.filed.stamp≥q.purchaseOrCompletion.stamp then
   some (lastDay q,q.prescribedFormByOwner && q.assessorInReceivingCounty && q.filed.stamp≤lastDay q)
 else none
theorem straddles_deadline (q : CountyFiling) (v : Nat × Bool) :
 properOffice q=some v ↔ q.filed.valid ∧ q.purchaseOrCompletion.valid ∧
    (ISO.afterMonths q.purchaseOrCompletion 36).valid ∧ q.purchaseOrCompletion.stamp≤q.filed.stamp ∧
    v.1=lastDay q ∧ (v.2=true ↔ q.prescribedFormByOwner ∧ q.assessorInReceivingCounty ∧
    (q.filed.stamp≤19960101 ∨ q.filed.stamp≤(ISO.afterMonths q.purchaseOrCompletion 36).stamp)) := by
 rcases v with ⟨d,v⟩;simp [properOffice,lastDay];grind
/-- Owner and file requirements are additional to the assessor's
    appraisal predicates. The amounts entered are assessed values. -/
def assessedAway (x : Bool × Bool × Replacement.Disaster) :=
 let d:=x.2.2
 if x.1 && x.2.1 then crossCounty d
 else crossCounty {d with receivingOrdinanceAfterConsultation:=false}
theorem approval_requires_filing (x : Bool × Bool × Replacement.Disaster) (r : Replacement.Quote)
   (h : assessedAway x=some r) (g : r.grant) :
 x.1 ∧ x.2.1 ∧ (crossCounty x.2.2=some r) ∧ x.2.2.receivingOrdinanceAfterConsultation := by
 unfold assessedAway at h
 dsimp only at h
 split at h
 · have e:=(different_county ..).mp h
   simp only [CrossCountyThreshold,Replacement.otherEligible] at e
   grind
 · have e:=(different_county ..).mp h
   simp [CrossCountyThreshold,Replacement.otherEligible,g] at e

theorem substitute_away (x : Bool × Bool × Replacement.Disaster) (r : Replacement.Quote) :
 assessedAway x=some r ↔
 (if x.1 ∧ x.2.1 then crossCounty x.2.2=some r
    else crossCounty {x.2.2 with receivingOrdinanceAfterConsultation:=false}=some r) ∧
 (r.grant → x.1 ∧ x.2.1 ∧ CrossCountyThreshold x.2.2 r ∧
   x.2.2.receivingOrdinanceAfterConsultation) := by
 have h:=approval_requires_filing x r
 have c:=different_county x.2.2 r
 simp [assessedAway] at *;grind

def duties (q : AlternativeSite) :=
 (movedClaim q).map (fun v=>(true,subjectTo q.changeOfOwnership,v.map (fun x=>(x.1,["110.1(f)","75"])) ))
theorem board_form_and_assessor (q : AlternativeSite) (v : Bool × Bool × Option (Date × List String)) :
 duties q=some v ↔ ∃ claim,movedClaim q=some claim ∧
    v.1=true ∧ v.2.1=subjectTo q.changeOfOwnership ∧
    v.2.2=claim.map (fun x=>(x.1,["110.1(f)","75"])) := by
 rcases v with ⟨a,b,c⟩;simp [duties];grind
end TaxLaw.ReplacementLaw
