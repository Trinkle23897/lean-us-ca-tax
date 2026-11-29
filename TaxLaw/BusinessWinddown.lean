import TaxLaw.CollectorChoice
import TaxLaw.Imported
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
inductive Basis6829 where
  | reimbursedInOrOnPrice | consumedAndSellerTaxUnpaid | billedAndCollectedUse | receiptedAndUseUnreportedUnpaid | none
  deriving ToJson, FromJson, Repr, DecidableEq
structure OneDebt where
  basisProvedWhileResponsible : Basis6829
  responsibleIncludingWhenDue : Bool
  unpaidVolunteerForNonprofit : Bool
  actuallyKnewDelinquencyOnOrAfterDue : Bool
  authorityAtDue : Bool
  authorityWhenKnew : Bool
  unableWithoutOthersApproval : Bool
  couldPayWhenKnewAndVoluntarilyChoseNotTo : Bool
  includingRelatedInterestPenaltiesCents : Nat
  deriving ToJson, FromJson, Repr
def culpable (x : OneDebt) :=
  x.basisProvedWhileResponsible != .none && x.responsibleIncludingWhenDue && !x.unpaidVolunteerForNonprofit &&
  x.actuallyKnewDelinquencyOnOrAfterDue && x.authorityAtDue && x.authorityWhenKnew &&
  !x.unableWithoutOthersApproval && x.couldPayWhenKnewAndVoluntarilyChoseNotTo
structure Closed where
  listedEntityBusinessTerminatedDissolvedOrAbandoned : Bool
  closure : Date
  actualDepartmentKnowledgeThroughListedMeans : Option Date
  otherAgencyInformed : Option Date
  unpaid : List OneDebt
  determination : Service
  deriving ToJson, FromJson, Repr
def longStop (c : Closed) := months (quarterDue c.closure) 96
def officerBy (c : Closed) := earlier (longStop c)
  (c.actualDepartmentKnowledgeThroughListedMeans.map fun d => months (quarterDue d) 36)
def issuerPortion (x : OneDebt) := if culpable x then x.includingRelatedInterestPenaltiesCents else 0
structure Officer where
  deadline : Date
  supportedPersonalAmountCents : Nat
  noticeWithinClock : Bool
  amountWithTimelyNoticeCents : Nat
  deriving ToJson, Repr, DecidableEq
def responsibility (c : Closed) : Officer :=
  let n := if c.listedEntityBusinessTerminatedDissolvedOrAbandoned then (c.unpaid.map issuerPortion).sum else 0
  let timely := (served c.determination).any (fun d => d.stamp ≤ (officerBy c).stamp)
  ⟨officerBy c,n,timely,if timely then n else 0⟩
def accountable : Article "CA:6829" := ⟨onFacts responsibility⟩
def windDown (c : Closed) : Except String Officer := do
  if !c.closure.valid || !c.listedEntityBusinessTerminatedDissolvedOrAbandoned ||
    [c.actualDepartmentKnowledgeThroughListedMeans,c.otherAgencyInformed].any
       (fun t => t.any fun d => !d.valid || d.stamp < c.closure.stamp) ||
    !(served c.determination).any (fun d => d.valid2025 && d.stamp ≥ c.closure.stamp &&
          c.actualDepartmentKnowledgeThroughListedMeans.any (fun k => k.stamp ≤ d.stamp)) then
    throw "Confirm 2025 service, actual department knowledge and per-period evidence. No tolling assumed."
  return responsibility c
def closure (solo early : Bool) : Closed :=
  let bill : OneDebt := ⟨.reimbursedInOrOnPrice,true,false,true,true,solo,!solo,true,2700000⟩
  ⟨true,⟨2020,1,31⟩,some ⟨if early then 2020 else 2023,3,2⟩,some ⟨2020,2,20⟩,
    [bill,{bill with responsibleIncludingWhenDue := false,includingRelatedInterestPenaltiesCents := 3100000}],
    .uspsSealedPrepaidRecordAddress ⟨2025,8,4⟩⟩
theorem title_insufficient (x : OneDebt) (c : Closed) (d : Date) :
    (x.unableWithoutOthersApproval || x.unpaidVolunteerForNonprofit → issuerPortion x = 0) ∧
    officerBy {c with otherAgencyInformed := some d} = officerBy c := by
  refine ⟨?_,rfl⟩
  unfold issuerPortion culpable
  grind

structure EntityUse where
  on : Date
  buyer : SalesAct.Residence
  officerManagerPartnerBeneficialOwnerOrMember : Bool
  vehicleVesselOrAircraftPurchased : Date
  proofOfUseHere : Option Date
  proofNeitherPaidSellerNorDepartmentNorDMV : Bool
  actualAuditOrComplianceKnowledge : Date
  dueIncludingAdditions : Nat
def coveredEntity (x : EntityUse) :=
  x.on.stamp ≥ 20260930 && x.buyer.shellPurposeFound &&
    x.officerManagerPartnerBeneficialOwnerOrMember &&
    x.proofOfUseHere.any (withinMonths x.vehicleVesselOrAircraftPurchased 12) &&
    x.proofNeitherPaidSellerNorDepartmentNorDMV
def entityLiability : Article "CA:6829.5" :=
  ⟨direct coveredEntity (fun x => (x.dueIncludingAdditions,months (quarterDue x.actualAuditOrComplianceKnowledge) 36))⟩
theorem added_later (x : EntityUse) (old : x.on.stamp ≤ 20251231) :
    coveredEntity x = false := by unfold coveredEntity; grind
end TaxLaw.Merchants
