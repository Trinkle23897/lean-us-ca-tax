import TaxLaw.ExciseClaimIntervals
import TaxLaw.ManagedAudit

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open Procedure (Application AuditEnd Material AuditBill criteria billed)

/-- The four sets of inspection materials and three external fee laws
    vary across the eleven parallel managed-audit statutes. -/
structure AuditScope where
  externalFees : List String
  activities : Bool
  materials : List Material
  inspectionSection : String

inductive RequiredItem where
  | period | transactions | liabilityProcedures | records | reviewSchedule
  | completionWindow | paymentWindow | furtherCriteria
  deriving DecidableEq, Repr, ToJson, FromJson

def agencyChecklist : List RequiredItem :=
  [.period,.transactions,.liabilityProcedures,.records,.reviewSchedule,
   .completionWindow,.paymentWindow,.furtherCriteria]

structure ManagedFile where
  application : Application
  actuallySelected : Bool
  agencyIdentified : List RequiredItem
  furtherCriteriaRequired : Bool
  checkedForUnreportedLiability : List Material
  offeredForAgencyVerification : List Material
  offeredAllComputations : Bool
  stage : AuditEnd
  deriving Repr, ToJson, FromJson

def coveredCharge (s : AuditScope) (x : Application) :=
  if s.externalFees.isEmpty then x.subjectToThisPart else s.externalFees.any x.subjectUnder.contains
def agencySupplied (f : ManagedFile) (i : RequiredItem) :=
  f.agencyIdentified.contains i || (i == .furtherCriteria && !f.furtherCriteriaRequired)
def requiredFiles (s : AuditScope) (f : ManagedFile) :=
  s.materials.all f.checkedForUnreportedLiability.contains
def suppliedFiles (s : AuditScope) (f : ManagedFile) :=
  f.offeredAllComputations && s.materials.all f.offeredForAgencyVerification.contains &&
    f.checkedForUnreportedLiability.all f.offeredForAgencyVerification.contains
def completeChecklist (s : AuditScope) (f : ManagedFile) :=
  agencyChecklist.all (agencySupplied f) && requiredFiles s f && suppliedFiles s f
def halfRate (s : AuditScope) (f : ManagedFile) :=
  f.actuallySelected && criteria s.externalFees f.application &&
    completeChecklist s f && Procedure.reduced f.stage
def exciseBill (s : AuditScope) (f : ManagedFile) := billed f.stage (halfRate s f)

theorem criteria_do_not_select (s : AuditScope) (f : ManagedFile) (declined : ¬f.actuallySelected) :
    halfRate s f = false := by simp [halfRate,declined]
theorem discount_requires_evidence (s : AuditScope) (f : ManagedFile) :
    halfRate s f ↔ f.actuallySelected ∧ criteria s.externalFees f.application ∧
       completeChecklist s f ∧ f.stage.requirementsSatisfied ∧ f.stage.completed ∧
       f.stage.verifiedByAgency ∧ f.stage.liabilityWithinAuditPeriod := by
  simp [halfRate,Procedure.reduced,and_assoc]
theorem audit_never_halves_principal (s : AuditScope) (f : ManagedFile) :
    (exciseBill s f).balanceCents - (exciseBill s f).interestCents = f.stage.unpaidCents ∧
    (exciseBill s f).interestCents ≤ (billed f.stage false).interestCents := by
  constructor
  · simp [exciseBill,billed]
  · unfold exciseBill
    cases halfRate s f
    · exact Nat.le_refl _
    · exact (Procedure.halves_before_rounding f.stage).1

def administerRows (src : String) (s : AuditScope) (f : ManagedFile) : Plan Effect :=
  ⟨src,[
    [clause True False (.instruction "The agency determines eligibility using resources efficiently for maximum program effectiveness."),
     clause (f.actuallySelected ∧ ¬criteria s.externalFees f.application) False
       (.review "Verify selection against the statutory prerequisites.")],
    [clause True False (.instruction "Participation is voluntary."),
     clause (¬f.application.agrees) False (.instruction "Do not enroll this account.")]]⟩
def eligibilityRows (src : String) (s : AuditScope) (f : ManagedFile) : Plan Effect :=
  let p := f.application
  ⟨src,[
   [clause (criteria s.externalFees p) False (.instruction "Prerequisites met. Agency selection is separate.")],
   [clause p.fewExemptions False (.instruction "Few or no statutory exemptions.")],
   [clause p.fewClearlyDefinedIssues False (.instruction "One or a small number of clearly defined issues.")],
   [clause (coveredCharge s p) (¬p.agrees) (.instruction "Covered by the specified charge and agrees to participate.")],
   [clause p.hasResourcesToComply False (.instruction "Sufficient resources to follow audit instructions.")]]⟩

def materialNames (xs : List Material) :=
  String.intercalate ", " (xs.map fun x => match x with
    | .records => "records" | .books => "books" | .papers => "papers"
    | .equipment => "equipment" | .meters => "meters" | .returns => "returns")

def checklistRows (src : String) (s : AuditScope) (f : ManagedFile) : Plan Effect :=
  let selected := f.actuallySelected
  let identify := fun (i : RequiredItem) (name : String) =>
    [clause selected False (Effect.instruction ("Agency must specify " ++ name ++ ".")),
     clause selected (agencySupplied f i) (Effect.review ("Missing " ++ name ++ "."))]
  let subjects := if s.activities then "transactions or activities" else "transactions"
  ⟨src,[
    [clause selected False (.instruction "Mutual duties attach upon selection.")],
    [clause selected False (.instruction "Identify the scope and instructions.")],
    identify .period "audit period",
    identify .transactions ("types of " ++ subjects),
    identify .liabilityProcedures "liability testing procedures",
    identify .records "records for review",
    identify .reviewSchedule ("review schedule for " ++ subjects),
    identify .completionWindow "audit completion period",
    identify .paymentWindow "payment period for principal and interest",
    identify .furtherCriteria "any further required criteria",
    [clause selected False (.instruction "Participant must examine and make materials available.")],
    [clause selected False (.instruction ("Check for unreported liability using " ++ materialNames s.materials ++ ".")),
     clause selected (requiredFiles s f) (.review "Check the omitted materials.")],
    [clause selected False (.instruction "Make all computations and examined materials available for verification."),
     clause selected (suppliedFiles s f) (.review "Supply omitted materials or computations.")],
    [clause selected False (.instruction "Same information required as for an ordinary audit.")]]⟩

def retainedRows (src : String) (s : AuditScope) (authorityInvoked : String) : Plan Effect :=
  sentence src (clause (authorityInvoked = s.inspectionSection) False (.instruction
    ("Managed audit does not limit examination under §" ++ authorityInvoked ++ " of " ++ materialNames s.materials ++ ".")))

def finalAuditRows (src : String) (s : AuditScope) (f : ManagedFile) : Plan Effect :=
  let reduced := halfRate s f
  let a := f.stage
  let alleged := Procedure.reduced a
  let due := a.lastDaySetByAgency
  ⟨src,[[
   clause (alleged ∧ ¬reduced) False (.review "Reconcile selection, criteria, agency instructions and records."),
   clause (reduced ∧ a.unpaidCents > 0) False (.rate a.ratePPMForPeriod 200),
   clause reduced False (.cents (exciseBill s f).interestCents),
   clause reduced False (.cents (exciseBill s f).balanceCents),
   clause (reduced ∧ due.valid) False (.deadline due),
   clause (reduced ∧ ¬due.valid) False (.review "Obtain the payment period specified by the agency."),
   clause f.actuallySelected a.requirementsSatisfied
     (.instruction "The agency may examine records by lawful means it determines.")]]⟩

def exampleAudit (s : AuditScope) : ManagedFile :=
  ⟨⟨true,true,true,true,true,s.externalFees⟩,true,agencyChecklist,false,s.materials,s.materials,true,
    ⟨true,true,true,true,2500000,90000,⟨2026,2,27⟩⟩⟩

theorem material_lists_differ :
    let basic : AuditScope := ⟨[],false,[.books,.records],"32453"⟩
    let additional : AuditScope := ⟨[],false,[.books,.papers,.records,.equipment],"30454"⟩
    (exciseBill basic (exampleAudit basic)).interestCents = 112500 ∧
    halfRate additional (exampleAudit basic) = false := by decide +kernel

end TaxLaw.StateProcedureLaw
