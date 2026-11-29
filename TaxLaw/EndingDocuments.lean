import TaxLaw.MinimumOrders
import TaxLaw.Ending
namespace TaxLaw.EnterpriseLaw
open Lean
open California
open CompanyLife (Certificate)
deriving instance Repr, ToJson, FromJson for Certificate
structure Delivered where
   certificate : Certificate
   received : Date
   filedBySecretary : Option Date
   deriving Repr,ToJson,FromJson
def datesOrdered (x : Delivered) :=
   x.received.valid && x.filedBySecretary.all (fun d => d.valid && x.received.stamp ≤ d.stamp)
def formalEnd (x : Delivered) :=
   if x.certificate == .other || x.certificate == .corporateLLCCancellation then none
   else x.filedBySecretary
def EndsOn (x : Delivered) (d : Date) :=
    x.filedBySecretary = some d ∧ (x.certificate = .certifiedDecree ∨
        x.certificate = .dissolutionAndRequiredWindingUp ∨ x.certificate = .foreignWithdrawal)
theorem filing_not_delivery (x : Delivered) (d : Date) :
    formalEnd x = some d ↔ EndsOn x d := by
   cases c : x.certificate <;> simp [formalEnd,EndsOn,c]
structure OfficialReply where
   dayUnder23331a : Option Date
   responseBy : Date
   informationProgramAndFormsRecommendCertifiedReturnReceiptIfMailed : Bool
   deriving Repr,DecidableEq,ToJson
def notice (x : Delivered) : Option OfficialReply :=
   if datesOrdered x then some ⟨formalEnd x,Statute.plusDays 21 x.received,true⟩ else none
def ProperReply (x : Delivered) (r : OfficialReply) :=
   datesOrdered x ∧ (∀ d : Date, r.dayUnder23331a = some d ↔ EndsOn x d) ∧
    r.responseBy = Statute.plusDays 21 x.received ∧
      r.informationProgramAndFormsRecommendCertifiedReturnReceiptIfMailed
theorem secretary_duties (x : Delivered) (r : OfficialReply) :
   notice x = some r ↔ ProperReply x r := by
  simp only [ProperReply,←filing_not_delivery]
  have same : (∀ d, r.dayUnder23331a = some d ↔ formalEnd x = some d) ↔ r.dayUnder23331a = formalEnd x := by
    cases r.dayUnder23331a <;> cases formalEnd x <;> simp
    rename_i x y
    exact ⟨fun h => (h y).mpr rfl, by intro h; simp [h]⟩
  rw [same];cases r;unfold notice;split <;> grind
structure FinalTax where
   forCorporateLLC23038c : Bool
   certificate : Delivered
   satisfiesReferencedCodeForEntity : Bool
   yearEnd : Date
   extendedDue : Date
   filed18601 : Date
   designatedFinalAsPrescribed : Bool
   noChapter2ReturnRequiredAfterThisOne : Bool
   noBusinessHereAfterYear : Bool
   deriving Repr,ToJson,FromJson
def qualifies (x : FinalTax) :=
   let c := x.certificate.certificate
   if x.forCorporateLLC23038c then c == .corporateLLCCancellation
   else c == .dissolutionAndRequiredWindingUp || c == .foreignWithdrawal
def goodFinal (x : FinalTax) :=
   datesOrdered x.certificate && x.yearEnd.valid && x.extendedDue.valid && x.filed18601.valid &&
    x.yearEnd.stamp ≤ x.filed18601.stamp && x.yearEnd.stamp ≤ x.extendedDue.stamp
-- The ending date of the period is exclusive. This tests a filed record;
-- without the document the waiver has not been established as of inquiry.
def canWaiveFollowing (x : FinalTax) :=
   if goodFinal x then
     some (x.filed18601.stamp ≤ x.extendedDue.stamp && x.designatedFinalAsPrescribed &&
           x.noChapter2ReturnRequiredAfterThisOne && x.noBusinessHereAfterYear &&
           qualifies x && x.satisfiesReferencedCodeForEntity &&
           x.certificate.filedBySecretary.any (fun d => d.stamp < (Procedure.months x.filed18601 12).stamp))
   else none
def SubsequentRelief (x : FinalTax) :=
  x.filed18601.stamp ≤ x.extendedDue.stamp ∧ x.designatedFinalAsPrescribed ∧
   x.noChapter2ReturnRequiredAfterThisOne ∧ x.noBusinessHereAfterYear ∧
   ((x.forCorporateLLC23038c ∧ x.certificate.certificate = .corporateLLCCancellation) ∨
    (¬x.forCorporateLLC23038c ∧ (x.certificate.certificate = .dissolutionAndRequiredWindingUp ∨
                                  x.certificate.certificate = .foreignWithdrawal))) ∧
   x.satisfiesReferencedCodeForEntity ∧
    ∃ d, x.certificate.filedBySecretary = some d ∧ d.stamp < (Procedure.months x.filed18601 12).stamp
theorem relief_after_final_year (x : FinalTax) (r : Bool) :
    canWaiveFollowing x = some r ↔ goodFinal x ∧ (r ↔ SubsequentRelief x) := by
  unfold SubsequentRelief canWaiveFollowing qualifies
  cases x.certificate.filedBySecretary <;> cases x.forCorporateLLC23038c <;>
   cases r <;> simp [and_assoc] <;> grind
end TaxLaw.EnterpriseLaw
