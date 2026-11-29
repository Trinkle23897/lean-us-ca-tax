import TaxLaw.CertificationAndSuspension
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
structure ServiceContract where
  written : Bool
  wageRegardlessOfReimbursement : Bool
  reportWithholdPayRegardless : Bool
  requiredBenefitsRegardless : Bool
  sharedRecruitHireAndFire : Bool
  keepRecords : Bool
  agreesTreatment : Bool
  deriving Repr,ToJson,FromJson
def usable (p : ServiceContract) :=
  Conform.coveredContract p.written p.wageRegardlessOfReimbursement p.reportWithholdPayRegardless
     p.requiredBenefitsRegardless p.sharedRecruitHireAndFire p.keepRecords p.agreesTreatment
theorem written_and_unconditional (p : ServiceContract) (v : Bool) :
 some (usable p)=some v ↔ (v=true ↔ p.written ∧ p.wageRegardlessOfReimbursement ∧
   p.reportWithholdPayRegardless ∧ p.requiredBenefitsRegardless ∧
   p.sharedRecruitHireAndFire ∧ p.keepRecords ∧ p.agreesTreatment) := by
 rw [Option.some.injEq,Bool.eq_iff_iff];simp [usable,Conform.coveredContract,and_assoc,iff_comm]

/-- Each count is for one customer's work site served by the
    individual. Both counts omit §414(q)(5) employees. Self-employed
    persons otherwise covered count only in testing the threshold. -/
structure AtSite where
 onDate : Date
 coveredWithoutSelfEmployed : Nat
 coveredOnlyForCount : Nat
 servingAtSite : Nat
 deriving Repr,ToJson,FromJson
def coveredCount (p : AtSite) := p.coveredWithoutSelfEmployed+p.coveredOnlyForCount
structure CalendarQuarter where
  paymentDate : Date
  allRelevantSitesAndChangesAfterExclusionsVerified : Bool
  observations : List AtSite
  deriving Repr,ToJson,FromJson
def validAt (d : Date) (p : AtSite) :=
  p.onDate.valid && p.onDate.year==d.year && p.onDate.quarter==d.quarter &&
      0<p.servingAtSite && coveredCount p ≤ p.servingAtSite
def atLeast85 (q : CalendarQuarter) : Option Bool :=
 if q.paymentDate.valid && q.allRelevantSitesAndChangesAfterExclusionsVerified &&
    !q.observations.isEmpty && q.observations.all (validAt q.paymentDate) then
    some (q.observations.any fun k => 85*k.servingAtSite≤100*coveredCount k)
 else none
def Hit (q : CalendarQuarter) :=
 ∃ r∈q.observations,17*r.servingAtSite≤20*(r.coveredWithoutSelfEmployed+r.coveredOnlyForCount)
theorem any_time_that_quarter (q : CalendarQuarter) (v : Bool) :
 atLeast85 q=some v ↔ q.paymentDate.valid ∧ q.allRelevantSitesAndChangesAfterExclusionsVerified ∧
 q.observations≠[] ∧ (∀ p∈q.observations,validAt q.paymentDate p) ∧ (v=true ↔ Hit q) := by
 have share (r : AtSite) : 85*r.servingAtSite≤100*coveredCount r ↔
     17*r.servingAtSite≤20*(r.coveredWithoutSelfEmployed+r.coveredOnlyForCount) := by unfold coveredCount; omega
 have eq : q.observations.any (fun k => 85*k.servingAtSite≤100*coveredCount k) = v ↔
               (v=true ↔ Hit q) := by
    rw [Bool.eq_iff_iff,iff_comm]
    simp [Hit,share,iff_comm]
 simp [atLeast85,eq,and_assoc]

def appliesAtWork : ServiceContract := ⟨true,true,true,true,true,true,true⟩
def twoDates (entrepreneursCovered : Nat) : CalendarQuarter :=
 ⟨⟨2025,3,31⟩,true,[⟨⟨2025,1,20⟩,84,entrepreneursCovered,100⟩,⟨⟨2025,3,31⟩,80,0,100⟩]⟩
end TaxLaw.DefinitionLaw
