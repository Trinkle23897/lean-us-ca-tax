import TaxLaw.BoundsOnDisallowance
namespace TaxLaw.BondLaw
open Lean
-- Replace a conclusion with its evidence when available.
-- The older privateIncome entry point uses an established
-- §149 conclusion. This one additionally requires the dates
-- and categories for that same conclusion to agree.
structure DocumentedHolder where
 investor : PrivateCase
 notice : Notice
 ordinaryDeadlineAndApprovedReliefVerified : Bool
 deriving Repr,FromJson,ToJson
def aligns (x : DocumentedHolder) (v : List Information) :=
 let u:=x.investor
 let n:=x.notice
 x.ordinaryDeadlineAndApprovedReliefVerified && n.issued==u.publicApprovals.issued &&
 n.privateBond && n.approvalNecessary && (n.certificationNecessary146==(fourths (volumeClass u)>0)) &&
 u.process.reportingMetAfterRelief==v.isEmpty
structure ReviewedHolder where
 missing : List Information
 holder : HolderReturn
 deriving Repr,ToJson
def checkedNotice (x : DocumentedHolder) : Except String ReviewedHolder := do
 let some m:=omissions x.notice | throw "Verify filing dates and issue calendar"
 if !aligns x m then throw "Filing evidence or stated status is inconsistent"
 let r←privateIncome x.investor
 return ⟨m,r⟩
theorem conclusion_requires_filing (x : DocumentedHolder) (v : ReviewedHolder) (h : checkedNotice x=.ok v) :
 omissions x.notice=some v.missing ∧ privateIncome x.investor=.ok v.holder ∧
 (Alt.exempt103 (initialDebt x.investor v.holder.population v.holder.qualifiesInClass) → v.missing=[]) := by
 unfold checkedNotice at h
 cases s:omissions x.notice <;>simp only [s] at h <;> try contradiction
 obtain ⟨b,t⟩:=ProtectedLaw.acceptOnly h
 obtain ⟨w,q,y⟩:=ExclusionLaw.successfulStep t
 cases Except.ok.inj y
 refine ⟨?_,q,?_⟩
 · rfl
 obtain ⟨_,_,_,_,_,_,e,_⟩:=charge_and_carry _ _ q
 intro g
 have p:=(e.mp g).2.2.2.2
 simp [Issue.general149] at p
 simp [aligns] at b
 simp;grind
def filedProject (day : Nat) (relief : Bool) : DocumentedHolder :=
 let base:=charityInvestor 450001
 let date:=California.Date.mk 2025 5 day
 let n:Notice:={sparse true with
   suppliedCompletely:=allItems.map (fun i=>(i,date)),
   grantedExtension?:=if relief then some date else none}
 let u:PrivateCase:={base with process:={base.process with reportingMetAfterRelief:=day≤15 || relief}}
 ⟨u,n,true⟩
def posted (x : DocumentedHolder) :=
 (checkedNotice x).toOption.map (fun v=>(v.missing.length,v.holder.owner.netTax))
def conflictingDates : DocumentedHolder :=
 let x:=filedProject 16 true
 {x with notice:={x.notice with willfulNeglect:=true}}
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000
theorem filed_dates :
 posted (filedProject 15 false)=some (0,24782) ∧
 posted (filedProject 16 false)=some (6,28562) ∧
 posted (filedProject 16 true)=some (0,24782) ∧
 posted conflictingDates=none := by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.BondLaw
