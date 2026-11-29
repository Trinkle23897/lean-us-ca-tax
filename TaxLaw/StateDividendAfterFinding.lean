import TaxLaw.YearOfInvestmentTax
namespace TaxLaw.SubSLaw
open Lean
inductive Decision where
 | agreement19441 | assessmentFinal | executedWithBoard | other
 deriving Repr,DecidableEq,ToJson,FromJson
/-- Evaluate as of "today" in elapsed whole days after the dates
    specified by RTC §23811(e)(2). All dividend and claim events in
    the data have already occurred. Deadline extensions are excluded. -/
structure Consent where
 kind : Decision
 stateSFromFirstFederalSYear : Bool
 epHere : Nat
 epUS : Nat
 validDividendFirstElection : Bool
 paymentAfterYear : Nat
 paidDay : Nat
 filedDay : Option Nat
 pending : Bool
 today : Nat
 deriving Repr,FromJson,ToJson
def canClaim (x : Consent) :=
 x.stateSFromFirstFederalSYear && x.kind != .other && x.epHere>0
def earlierClaim (x : Consent) : SmallFirm.ConsentDividend :=
 ⟨canClaim x && x.validDividendFirstElection,x.epHere,x.epUS,x.paidDay,x.paymentAfterYear,
  x.filedDay,x.pending⟩
def beforeToday (x : Consent) :=
 (x.paymentAfterYear==0 || x.paidDay≤x.today) && !x.filedDay.any (· >x.today)
def stateClaim (x : Consent) : Option (Nat × Bool × Nat) :=
 if beforeToday x then
 let timely:=SmallFirm.timelyClaim (earlierClaim x)
 some (if timely then x.paymentAfterYear else 0,
       canClaim x && (x.today≤120 || (timely && x.pending)), if timely then 2 else 0)
 else none
def AllDeadlines (x : Consent) :=
 canClaim x ∧ x.validDividendFirstElection ∧ 0<x.paymentAfterYear ∧
 x.paymentAfterYear+x.epUS≤x.epHere ∧ x.paidDay≤90 ∧
 ∃ n,x.filedDay=some n ∧ x.paidDay≤n ∧ n≤120
theorem collection_and_assessment (x : Consent) (v : Nat × Bool × Nat) :
 stateClaim x=some v ↔ beforeToday x ∧
 ((AllDeadlines x ∧ v.1=x.paymentAfterYear ∧ v.2.2=2) ∨
   (¬AllDeadlines x ∧ v.1=0 ∧ v.2.2=0)) ∧
 (v.2.1=true ↔ canClaim x ∧ (x.today≤120 ∨ (AllDeadlines x ∧ x.pending))) := by
 have t : SmallFirm.timelyClaim (earlierClaim x)=true ↔ AllDeadlines x := by
   cases z:x.filedDay <;>simp [SmallFirm.timelyClaim,earlierClaim,AllDeadlines,z] <;>grind
 rcases v with ⟨a,b,c⟩
 unfold stateClaim
 cases h:beforeToday x <;>cases m:SmallFirm.timelyClaim (earlierClaim x) <;>simp_all <;>grind
def timelyDividend (n : Nat) : Consent :=
 ⟨.agreement19441,true,24000,8000,true,16000,90,some n,true,121⟩
end TaxLaw.SubSLaw
