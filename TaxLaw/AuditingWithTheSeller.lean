import TaxLaw.SalesAdministration
import TaxLaw.ManagedAudit
import TaxLaw.SalesRefundRecipients
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure
deriving instance Repr, ToJson, DecidableEq for Procedure.Instruction,Procedure.AuditDuties

inductive JointAudit where
  | eligible (x : Application)
  | selected (actual : Bool)
  | access (ordinaryInspection : TraderRights.Inspection) (filed : Bool)
  | finish (x : SalesAudit)
  deriving Repr, ToJson, FromJson

inductive JointAuditEffect where
  | voluntaryEfficientSelection (prerequisites : Bool)
  | noDutiesHere | mustIdentifyAndProduce (duties : AuditDuties)
  | preserved (separateAuthority : AdministrativeRule)
  | bill (amounts : SalesAnalysis)
  deriving Repr, ToJson, DecidableEq

def managedAssessment (k : String) : ProcedureRule JointAudit JointAuditEffect
  | .eligible x => do
    guard (k=="managed7076" || k=="7076.1")
    return .onlyWhen (criteria [] x) (.voluntaryEfficientSelection false) (.voluntaryEfficientSelection true)
  | .selected yes => do
    guard (k=="7076.2")
    return invoke (auditDuties false salesMaterial) yes .noDutiesHere .mustIdentifyAndProduce
  | .access x filed => do
    guard (k=="7076.3")
    let power ← resolve (boardPowers "7054") (.audit x filed)
    return .onlyWhen true .noDutiesHere (.preserved power)
  | .finish x => do
    guard (k=="7076.4")
    let a ← (salesAudit x).toOption
    return .onlyWhen a.selected .noDutiesHere (.bill a)

theorem ordinary_authority_survives (x : TraderRights.Inspection) (filed : Bool) :
    resolve (managedAssessment "7076.3") (.access x filed)=
      (resolve (boardPowers "7054") (.audit x filed)).map JointAuditEffect.preserved := by
  let p := resolve (boardPowers "7054") (.audit x filed)
  change (p.bind (fun a => some (Resolution.onlyWhen true JointAuditEffect.noDutiesHere
    (.preserved a)))).map Resolution.result = p.map JointAuditEffect.preserved
  cases p <;> rfl

def finalized (verified : Bool) := JointAudit.finish (verifiedSales verified)
def auditAmount (verified : Bool) :=
  match resolve (managedAssessment "7076.4") (finalized verified) with
  | some (.bill a) => some (a.auditBill.interestCents,a.auditBill.balanceCents)
  | _ => none

theorem verification_halves_only_interest :
   auditAmount false=some (225000,2725000) ∧ auditAmount true=some (112500,2612500) :=
   by decide +kernel

theorem sales_audit_relief (k : String) (x : JointAudit) (v : JointAuditEffect) :
    resolve (managedAssessment k) x=some v ↔ permits (managedAssessment k) x v :=
  prescribed_effect (managedAssessment k) x v
end TaxLaw.ReturnsAndCollectionLaw
