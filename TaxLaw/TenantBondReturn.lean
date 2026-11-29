import TaxLaw.CorrectedRental
namespace TaxLaw.FinancingLaw
open Lean
open Issue
def ConsistentProject (x : RenterIssue) (v : OccupiedIssue) : Prop :=
 let bill:=v.investor
 let q:=updatedBond x v.statusPreserved
 Alt.exempt103 (debt q)=v.statusPreserved ∧
 bill.federalTaxable=(if v.statusPreserved then 0 else q.interestReceived) ∧
 bill.stateTaxable=(if q.californiaOrLocal then 0 else q.interestReceived) ∧
 bill.federalPreference=Alt.preference57 (debt q) ∧
 bill.separateOperatorPenalty=operatorFee (rentalOperator x) ∧
 bill.owner.netTax=bill.owner.federal.line.netTax+bill.owner.california.netTax
instance (x : RenterIssue) (v : OccupiedIssue) : Decidable (ConsistentProject x v) := by
 unfold ConsistentProject;infer_instance
def recordTenancy (x : RenterIssue) : Except String OccupiedIssue := do
 if !scopeRental x then throw "Review tenant counts, active 40/60 election, conditions at issuance, continuing status and available remedies"
 let some d:=preservesStatus x | throw "Determine the reasonable period for correction or check another remedy"
 let u ← investor (updatedBond x d)
 let v:=recordIssue x d u
 if ConsistentProject x v then return v else throw "Reconcile federal exclusion, state interest, preference and separate issuer penalty"
def Receipt142 (x : RenterIssue) (v : OccupiedIssue) : Prop :=
 scopeRental x ∧ keepEligible x.resident=v.countTenant ∧
 allocation142 (actualRental x)=v.metDuringInterval ∧
 (if v.metDuringInterval then v.statusPreserved=true else corrected x.cure=some v.statusPreserved) ∧
 investor (updatedBond x v.statusPreserved)=.ok v.investor ∧ ConsistentProject x v
theorem from_issue_to_interest (x : RenterIssue) (v : OccupiedIssue) (h : recordTenancy x=.ok v) :
 Receipt142 x v := by
 unfold recordTenancy at h
 obtain ⟨a,h⟩:=ProtectedLaw.acceptOnly h
 cases m:preservesStatus x <;> simp only [m] at h <;> try contradiction
 rename_i d
 obtain ⟨u,k,t⟩:=ExclusionLaw.successfulStep h
 change (if ConsistentProject x (recordIssue x d u) then Except.ok (recordIssue x d u)
       else Except.error _) = Except.ok v at t
 split at t <;> try contradiction
 rename_i h'
 cases Except.ok.inj t
 refine ⟨?_,rfl,rfl,?_,k,h'⟩
 · simpa using a
 · simp only [preservesStatus] at m
   change if allocation142 (actualRental x) then d=true else corrected x.cure=some d
   split <;>grind
def residentNet (x : RenterIssue) :=
 (recordTenancy x).toOption.map fun k=>
 (k.metDuringInterval,k.investor.federalTaxable,k.investor.separateOperatorPenalty,
  k.investor.owner.federal.line.netTax,k.investor.owner.california.netTax,k.investor.owner.netTax)
end TaxLaw.FinancingLaw
