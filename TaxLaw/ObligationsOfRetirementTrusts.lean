import TaxLaw.AmountOfDeathRelief
import TaxLaw.ProhibitedPlan
namespace TaxLaw.FiduciaryLaw
open Lean
open TaxExempt (PlanKind Price Note Approval)

def PriceTest (paid : Nat) : Price → Prop
  | .registeredMarket p => paid=p
  | .otherMarket p | .directlyIssued p => paid≤p
  | .underwritten p same => paid≤p ∧ same

/-- The Quote constructor specifies how the comparative price
    was established. Measure assets and holdings immediately
    after acquisition, all in a common exact unit. -/
def DeemedSecurity (x : Note) :=
   PriceTest x.price x.source ∧ 0<x.issueOutstanding ∧ 0<x.trustAssets ∧
   4*x.heldByTrust≤x.issueOutstanding ∧ x.issueOutstanding≤2*x.independentHoldings ∧
   4*x.heldRelatedObligations≤x.trustAssets

theorem issue_and_assets (x : Note) (b : Bool) :
    some (TaxExempt.deemedSecurity x)=some b ↔ (b ↔ DeemedSecurity x) := by
  have h : TaxExempt.acceptablePrice x.price x.source ↔ PriceTest x.price x.source := by
    cases x.source <;> simp [TaxExempt.acceptablePrice, PriceTest]
  cases b <;> simp [TaxExempt.deemedSecurity,DeemedSecurity,←h,and_assoc] <;> grind

/-- Has the required written approval from more than half of
    the independent trustees, with no prior qualifying refusal.
    Value unsecured loans ignoring deemed security. A continuing
    loan must be payable on demand. -/
def EmployerException (q : Approval) :=
   ¬q.brandNewOrRenewed ∨
    (2*q.federallyBarredAsSecurity>q.employerAssets ∧
     2*q.approvedInWriting>q.independentTrustees ∧ ¬q.previousRefusal ∧
     4*q.unsecuredDisregardingDeemedSecurity≤q.trustAssets)

def employerSafe (p : Bool × Approval) :=
  p.1 && TaxExempt.employerException p.2

theorem loans_at_interest (x : Bool × Approval) (v : Bool) :
    some (employerSafe x)=some v ↔ (v ↔ x.1 ∧ EmployerException x.2) := by
  cases v <;> simp [employerSafe,EmployerException,TaxExempt.employerException,and_assoc] <;> grind

def debtCertificate (p : Nat) : Note :=
  ⟨.underwritten 100 true,100,400,100,200,400,p⟩
def loanVote (p : Nat) := (true, Approval.mk true 200 101 4 p false 100 400)

theorem quarter_and_majority :
   TaxExempt.deemedSecurity (debtCertificate 100)=true ∧
   TaxExempt.deemedSecurity (debtCertificate 101)=false ∧
   employerSafe (loanVote 2)=false ∧ employerSafe (loanVote 3)=true := by decide +kernel
end TaxLaw.FiduciaryLaw
