import TaxLaw.IncomeProcedurePeriod
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
inductive Election where
  | waiver2004 | preserveClaim2004 | waiver2011
  deriving DecidableEq
structure PastClaim where
  election : Election
  applied : Date
  liabilityYearBegan : Nat
  abusiveTransaction : Bool
  offshoreArrangement : Bool
  irsOffshore2003Eligible : Bool
  criminalComplaintOrInvestigationOnSnapshot : Bool
  compliantAmendments : Bool
  requiredAmountPaidOrValidInstallmentFulfilled : Bool
  penaltyAlreadyPaid : Bool
  penalty19164 : Bool
  penalty19138or197775 : Bool
  assessmentFinalBeforeSnapshot : Bool
  assessmentDueBeforeSnapshot : Bool
  penaltyAfterJuly2011ForNonexemptAssessment : Bool
def window (p : PastClaim) (last : Bool) :=
 let d := p.applied
 if last then d.year==2011 && 8≤d.month && d.month≤10 && p.liabilityYearBegan<2011 &&
    (p.abusiveTransaction || p.offshoreArrangement)
 else d.year==2004 && d.stamp ≤ (⟨2004,4,15⟩ : Date).stamp &&
    p.liabilityYearBegan<2003 && p.abusiveTransaction
def enrolled (p : PastClaim) (last : Bool) :=
 p.applied.valid && window p last && last==(p.election==.waiver2011) &&
 (last || !p.irsOffshore2003Eligible) && !p.criminalComplaintOrInvestigationOnSnapshot &&
 p.compliantAmendments && p.requiredAmountPaidOrValidInstallmentFulfilled
def mayAbate (p : PastClaim) :=
 !p.penaltyAlreadyPaid &&
   match p.election with
   | .waiver2004 => !p.assessmentFinalBeforeSnapshot
   | .preserveClaim2004 => !p.assessmentDueBeforeSnapshot && !p.penalty19164
   | .waiver2011 => !p.penalty19138or197775 &&
        !(p.penaltyAfterJuly2011ForNonexemptAssessment && p.assessmentFinalBeforeSnapshot)
def optionRule (last : Bool) :=
 direct (fun x : PastClaim => enrolled x last)
  (fun x => (mayAbate x,x.election==.preserveClaim2004,"Covered criminal actions restricted."))
def bars := onFacts (fun x : PastClaim => (x.criminalComplaintOrInvestigationOnSnapshot,x.penaltyAlreadyPaid))
theorem prior_only (p : PastClaim) (h : p.applied.year=2025) (b : Bool) :
    enrolled p b = false := by cases b <;> simp [enrolled,window,h]
def window2004 : Article "CA:19751" := ⟨direct (fun p : PastClaim => p.applied.valid) (fun p => window p false)⟩
def option2004 : Article "CA:19752" := ⟨optionRule false⟩
def exclusion2004 : Article "CA:19753" := ⟨bars⟩
def entry2004 : Article "CA:19754" := ⟨onFacts (fun p : PastClaim => enrolled p false)⟩
def window2011 : Article "CA:19761" := ⟨direct (fun p : PastClaim => p.applied.valid) (fun p => window p true)⟩
def option2011 : Article "CA:19762" := ⟨optionRule true⟩
def exclusion2011 : Article "CA:19763" := ⟨bars⟩
def entry2011 : Article "CA:19764" := ⟨onFacts (fun p : PastClaim => enrolled p true)⟩
end TaxLaw.TaxableYear
