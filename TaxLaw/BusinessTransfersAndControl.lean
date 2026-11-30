import TaxLaw.BusinessWinddown
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, ToJson, FromJson for SuccessorNotice, EntityUse

inductive BusinessChange where
  | successor (q : Succession)
  | cleared (duePerRecordsAtIssue : Nat) (alternativeSecurityApproved : Bool)
  | enforce (q : SuccessorNotice)
  | closed (q : Closed)
  | shellCompany (q : EntityUse) (determinationServed : Option Service)
  deriving Repr, ToJson, FromJson

inductive OwnerExposure where
  | outsideScope
  | withholdCents (n : Nat)
  | buyer (result : Clearance)
  | certificatePermitted (securityExemptFrom6701Cap : Bool)
  | noticePermitsRedetermination (lastDay : Date) (possiblePenaltyRelief needSwornStatement : Bool)
  | expiredNotice (lastDay : Date)
  | liableOfficer (report : Officer)
  | postEnactmentOnly
  | delinquentCompanyUse (amount : Nat) (serveBy : Date) (timely : Option Bool)
  deriving Repr, ToJson, DecidableEq

def holdBusiness (k : String) : ProcedureRule BusinessChange OwnerExposure
 | .successor x => do
   guard (k=="6811" || k=="6812")
   let b ← (clearance x).toOption
   return .onlyWhen x.contractBusinessOrStockForValue .outsideScope
     (if k="6811" then .withholdCents b.furtherWithholdingCents else .buyer b)
 | .cleared due secure => do
   guard (k=="6813")
   return .onlyWhen (due==0 || secure) .outsideScope (.certificatePermitted (due>0 && secure))
 | .enforce q => do
   guard (k=="6814" && q.reported.valid)
   let d ← served q.notice
   guard (d.valid && q.reported.stamp≤d.stamp)
   let last := months q.reported 36
   return ⟨q.obligation,d.stamp>last.stamp,.outsideScope,
      .noticePermitsRedetermination last (excused q.cause) (filingOutstanding q.cause),
      .expiredNotice last⟩
 | .closed x => do
   guard (k=="6829")
   let d ← (windDown x).toOption
   return .onlyWhen true .outsideScope (.liableOfficer d)
 | .shellCompany q notice => do
   guard (k=="6829.5" && q.on.valid)
   if q.on.stamp<20260930 then return .onlyWhen false .postEnactmentOnly .outsideScope
   guard (q.vehicleVesselOrAircraftPurchased.valid && q.actualAuditOrComplianceKnowledge.valid &&
      !q.proofOfUseHere.any (fun d => !d.valid || d.stamp>q.actualAuditOrComplianceKnowledge.stamp))
   let last := months (quarterDue q.actualAuditOrComplianceKnowledge) 36
   let servedBy := notice.map fun s => (served s).any fun d => d.valid &&
                 q.actualAuditOrComplianceKnowledge.stamp≤d.stamp && d.stamp≤last.stamp
   return .onlyWhen (coveredEntity q) .outsideScope (.delinquentCompanyUse q.dueIncludingAdditions last servedBy)

def coveredShell (y : Nat) : BusinessChange :=
  .shellCompany ⟨⟨y,10,1⟩,⟨.closeCorpOrLLC,false,100,true,true⟩,true,⟨y,10,1⟩,
       some ⟨y,10,2⟩,true,⟨y,10,3⟩,260000⟩ none

set_option maxRecDepth 20000 in
theorem last_day_clearance :
    resolve (holdBusiness "6811") (.successor (takeover 4 true false))=some (.withholdCents 4000000) ∧
    resolve (holdBusiness "6811") (.successor (takeover 5 true false))=some (.withholdCents 0) ∧
    resolve (holdBusiness "6811") (.successor (takeover 5 false false))=some (.withholdCents 4000000) ∧
    resolve (holdBusiness "6829.5") (coveredShell 2025)=some .postEnactmentOnly :=
  by decide +kernel

theorem successor_and_control (k : String) (x : BusinessChange) (v : OwnerExposure) :
    resolve (holdBusiness k) x=some v ↔ permits (holdBusiness k) x v :=
  prescribed_effect (holdBusiness k) x v
end TaxLaw.ReturnsAndCollectionLaw
