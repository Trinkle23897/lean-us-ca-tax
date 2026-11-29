import TaxLaw.BuyingOffice
namespace TaxLaw.EnterpriseLaw
open Lean
open California
structure OfficeFinding where
  eligibleForDiscretionaryOrder : Bool
  petitionFactsAndFurtherEvidenceWaive19542 : Bool
  noChapter2Business : Bool
  noChapter3Source : Bool
  confirmFactsOrExplainBy : Option Date
  sellersAnnuallyReportAttributedCAEmployees : Bool
  deriving Repr,DecidableEq,ToJson
def due (q : Petition) := Statute.plusDays 15 (Procedure.months q.fiscalYearEnd 2)
def verified (q : Petition) :=
    q.asOf.valid && q.fiscalYearEnd.valid && q.asOf.stamp ≤ q.fiscalYearEnd.stamp &&
    staffOK q.corporation &&
    q.determinationFTB.all (fun d => d.effective.valid && (d.noChapter2Business || d.noChapter3Source))
def officeOrder (q : Petition) : OfficeFinding :=
   let on := q.asOf.stamp ≥ 19940101
   let d := inForce q
   ⟨on && canAsk q.corporation,on && q.petitionFiled,d.any (·.noChapter2Business),d.any (·.noChapter3Source),
     d.map fun _ => due q,d.isSome && 100 < q.corporation.totalApplicantEmployeesInCA⟩
def decision (q : Petition) := if verified q then some (officeOrder q) else none
def Duties (q : Petition) (v : OfficeFinding) :=
   verified q ∧
   (v.eligibleForDiscretionaryOrder ↔ 19940101 ≤ q.asOf.stamp ∧ OfficeEligible q.corporation) ∧
   (v.petitionFactsAndFurtherEvidenceWaive19542 ↔ 19940101 ≤ q.asOf.stamp ∧ q.petitionFiled) ∧
   (v.noChapter2Business ↔ ∃ d, LiveOrder q d ∧ d.noChapter2Business) ∧
   (v.noChapter3Source ↔ ∃ d, LiveOrder q d ∧ d.noChapter3Source) ∧
   v.confirmFactsOrExplainBy = (inForce q).map (fun _ => due q) ∧
   (v.sellersAnnuallyReportAttributedCAEmployees ↔ (∃ d, LiveOrder q d) ∧
      100 < q.corporation.totalApplicantEmployeesInCA)
theorem agency_findings (q : Petition) (r : OfficeFinding) :
    decision q = some r ↔ Duties q r := by
   simp only [Duties,decision,officeOrder,←remains_five_years,←all_companies]
   cases k : inForce q <;> rcases r with ⟨a,b,c,d,e,f⟩ <;> simp <;> grind
theorem filing_isnt_grant (q : Petition) (noneGiven : q.determinationFTB = none) :
   let a := officeOrder {q with petitionFiled := true}
   ¬a.noChapter2Business ∧ ¬a.noChapter3Source ∧ a.confirmFactsOrExplainBy = none := by
   simp [officeOrder,inForce,noneGiven]
end TaxLaw.EnterpriseLaw
