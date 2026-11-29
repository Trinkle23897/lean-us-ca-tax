import TaxLaw.CentralAudit
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Elections where
  finalNoticeIssued : Date
  issuesFinal : Date
  electionFiled : Option Date
  lastStatementToIRSAndAllReviewedYearPartners : Option Date
  dcHolidays : List Date
  revokedWithConsent : Bool
  deriving Repr,ToJson,FromJson
structure Compliance where
  electionDue : Date
  deliverBy : Date
  pushesOut : Bool
  deriving Repr,ToJson,DecidableEq
def electionPeriods (x : Elections) : Except String Compliance := do
  let start := x.finalNoticeIssued
  let endDay := x.issuesFinal
  let a := x.electionFiled
  let b := x.lastStatementToIRSAndAllReviewedYearPartners
  if !start.valid || !endDay.valid || endDay.stamp<start.stamp ||
      (a.toList++b.toList++x.dcHolidays).any (fun t => !t.valid) ||
      a.any (fun t => t.stamp<start.stamp) ||
      b.any (fun t => t.stamp<endDay.stamp || a.all (fun k => k.stamp>t.stamp)) then
    throw "Verify issuance, actual finality, election, and delivery to all."
  let some electBy := Returns.following (days 45 start) x.dcHolidays | throw "No date verified."
  let some deliverBy := Returns.following (days 60 endDay) x.dcHolidays | throw "No date verified."
  return ⟨electBy,deliverBy,!x.revokedWithConsent &&
    a.any (fun t => t.stamp≤electBy.stamp) && b.any (fun t => t.stamp≤deliverBy.stamp)⟩
def alternative : Article "US:6226" := ⟨onFacts electionPeriods⟩
def federalIU (oneNetPositiveOrdinary : Nat) := 37*oneNetPositiveOrdinary
def payment : Article "US:6225" :=
  ⟨direct (fun q : Nat × Bool => !q.2) (fun (oneNetGroup,_modifiedOrPushedOut) => federalIU oneNetGroup)⟩
inductive ShareGroup where
  | ordinaryCorporation | exemptNonBusiness | resident | tieredOrNonresident | unitary
  deriving Repr,DecidableEq,ToJson,FromJson
structure Interest where
  classOfPartner : ShareGroup
  ordinaryPositiveIncrease : Nat
  apportionedOrSourcedToCA : Nat
  previouslyReportedAndPaidInCA : Bool
  deriving Repr,ToJson,FromJson
def common (x : Interest) := !x.previouslyReportedAndPaidInCA
def corporateTaxBase (x : Interest) :=
  if common x && x.classOfPartner==.ordinaryCorporation then x.apportionedOrSourcedToCA else 0
def personalTaxBase (x : Interest) :=
  if !common x then 0 else
  match x.classOfPartner with
  | .resident => x.ordinaryPositiveIncrease
  | .tieredOrNonresident => x.apportionedOrSourcedToCA
  | _ => 0
theorem no_duplicate_payment (x : Interest) (amended : x.previouslyReportedAndPaidInCA) :
    corporateTaxBase x = 0 ∧ personalTaxBase x = 0 := by simp [corporateTaxBase,personalTaxBase,common,amended]
end TaxLaw.Disputes
