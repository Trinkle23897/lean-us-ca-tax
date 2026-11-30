import TaxLaw.SalesClaimWindows
import TaxLaw.DeterminationService
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure Merchants
deriving instance Repr, FromJson, ToJson for ClassClaim

/-- A list of actual subsequent payments, in cents, tagged with the
    unique determination to which each was applied. -/
structure PartialPayments where
  original : SalesTiming
  form : ClassClaim
  fromArticle : String
  determination : Nat
  balanceAtClaim : Nat
  subsequent : List (Nat × Nat)
  deriving Repr, ToJson, FromJson

def attributed (id : Nat) (xs : List (Nat × Nat)) : Nat :=
  ((xs.filter (fun p => p.1 == id)).map Prod.snd).sum

theorem distinct_payments (id other amount : Nat) (xs : List (Nat × Nat)) (h : other≠id) :
    attributed id ((other,amount)::xs)=attributed id xs := by simp [attributed,h]

inductive SalesProcess where
  | partialPayments (q : PartialPayments)
  | elapsed (allApplicablePeriodsExpired filedWithinTime : Bool)
  | disallowed (day : Date) (noticeToClaimant : Option Delivery)
  deriving Repr, ToJson, FromJson

inductive SalesInstruction where
  | noDeemedClaim
  | timelyFor (laterCents : Nat)
  | demandWaived | noWaiverHere
  | mustServeBy (lastDay : Date) (properlyAndTimely : Bool)
  deriving Repr, DecidableEq, ToJson

def salesPreservation (k : String) : ProcedureRule SalesProcess SalesInstruction
  | .partialPayments q => do
    guard (k=="6902.6" && !q.original.claim.dates.isCredit)
    let filed ← q.original.claim.dates.properClaimFiled
    let v ← resolve (timingOrder "6902") q.original
    let proper := v.mayApproveWithin6902 && validClass q.form
    let facts : PartialClaim :=
      ⟨filed.year≥2017,if proper then ["6902","6904"] else [],q.fromArticle,q.balanceAtClaim>0,true⟩
    let rule := laterPaid ["6902","6904"] ["6481","6511","6536"]
    let cents := attributed q.determination q.subsequent
    return .onlyWhen (rule.trigger facts) .noDeemedClaim (.timelyFor cents)
  | .elapsed expired onTime => do
    guard (k=="6905")
    return .onlyWhen (expired && !onTime) .noWaiverHere .demandWaived
  | .disallowed day n => do
    guard (k=="6906" && day.valid)
    let endDay := California.Statute.plusDays 30 day
    let good := n.any fun d => d.purpose == .deficiency && (officialDay d).any
      (fun s => day.stamp≤s.stamp && s.stamp≤endDay.stamp)
    return .onlyWhen good (.mustServeBy endDay false) (.mustServeBy endDay true)

def partialAmounts (allMembersSigned : Bool) : SalesProcess :=
  .partialPayments ⟨overdueSales 5 true,⟨true,true,[(true,true),(true,allMembersSigned)]⟩,
    "6481",75,200000,[(75,50000),(76,180000),(75,70000)]⟩

theorem all_members_and_same_bill :
  resolve (salesPreservation "6902.6") (partialAmounts true)=some (.timelyFor 120000) ∧
  resolve (salesPreservation "6902.6") (partialAmounts false)=some .noDeemedClaim :=
  by decide +kernel

def portalRejection (hadUndeliverableMail : Bool) :=
  SalesProcess.disallowed ⟨2025,6,1⟩ (some (julyService .deficiency hadUndeliverableMail))

theorem rejection_uses_deficiency_service :
  resolve (salesPreservation "6906") (portalRejection true)=some (.mustServeBy ⟨2025,7,1⟩ true) ∧
  resolve (salesPreservation "6906") (portalRejection false)=some (.mustServeBy ⟨2025,7,1⟩ false) :=
  by decide +kernel

theorem seller_preservation (k : String) (x : SalesProcess) (v : SalesInstruction) :
    resolve (salesPreservation k) x=some v ↔ permits (salesPreservation k) x v :=
  prescribed_effect (salesPreservation k) x v
end TaxLaw.ReturnsAndCollectionLaw
