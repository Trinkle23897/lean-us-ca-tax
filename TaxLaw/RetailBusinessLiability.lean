import TaxLaw.AmnestyApplications
import TaxLaw.RetailImportPresumptions
import TaxLaw.BusinessWinddown
import TaxLaw.SuccessorSale
import TaxLaw.ExciseCollectionSafeguards
import TaxLaw.ExcisePaymentPlan

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure SuccessorDemand where
  sale : Merchants.Succession
  service : Merchants.Service
  reconsiderationFiled : Option Date
  decisionServed : Option Date
  amountRedetermined : Option Nat
  includedPenalty : Nat
  excuse : Procedure.Cause
  deriving Repr, ToJson, FromJson
def buyerNoticeDay (x : SuccessorDemand) :=
  (Merchants.served x.service).filter fun t => t.valid && x.sale.bought.valid && x.sale.bought.stamp ≤ t.stamp &&
    x.sale.releaseOn.valid && x.sale.bought.stamp ≤ x.sale.releaseOn.stamp && x.sale.releaseOn.stamp ≤ t.stamp &&
    [x.sale.requestReceived,x.sale.recordsAvailable,x.sale.clearanceIssuedOrBoardPaidReceiptProduced,
      x.sale.agencyMailedRequiredSumToRecordAddress].all (fun day => day.all Date.valid) &&
    x.sale.purchaseReported.any (fun r => r.valid && Procedure.withinMonths r 36 t)
def successorFinal (x : SuccessorDemand) : Option (Date × Nat) := do
  let served ← buyerNoticeDay x
  let deadline := California.Statute.plusDays 30 served
  let debt := (Merchants.buyerRisk x.sale).personalExposureOnThisFailureCents
  guard (debt > 0 && x.reconsiderationFiled.all (fun d => d.valid && served.stamp ≤ d.stamp))
  if let some filed := x.reconsiderationFiled.filter (withinProgram served deadline) then
    let order ← x.decisionServed
    let amount ← x.amountRedetermined
    guard (order.valid && filed.stamp ≤ order.stamp && amount ≤ x.sale.moneyPropertyAndAssumedLiabilitiesCents)
    return (California.Statute.plusDays 30 order,amount)
  return (deadline,debt)
def buyerDemandRows (src : String) (x : SuccessorDemand) : Plan RegionalEffect :=
  let r := Merchants.buyerRisk x.sale
  let subject := r.personalExposureOnThisFailureCents > 0
  let served := buyerNoticeDay x
  let timely := subject && served.isSome
  let finalDay := successorFinal x
  let amount := (finalDay.map Prod.snd).getD r.personalExposureOnThisFailureCents
  let relief := timely && Procedure.excused x.excuse && x.includedPenalty ≤ amount
  ⟨src,[regionalRow subject "Enforce by service in deficiency manner. Last day from purchase notification." ++
      dueOn (subject && x.sale.purchaseReported.any Date.valid) (r.enforceThrough.getD x.sale.bought) ++
      seek (subject && !timely) "Verify timely service, dates and prior withholding or discharge." ++
      regionalRow timely "May petition for reconsideration by this day." ++
      dueOn timely (California.Statute.plusDays 30 (served.getD x.sale.bought)) ++
      regionalRow finalDay.isSome "Final, due and collectible then. No additional late-payment penalty." ++
      dueOn finalDay.isSome ((finalDay.map Prod.fst).getD x.sale.bought) ++ regionalAmount finalDay.isSome amount ++
      seek (timely && finalDay.isNone) "Check petition and service of the redetermination.",
    regionalRow relief "Board may relieve the penalty included in the notice." ++ regionalAmount relief x.includedPenalty,
    regionalRow (Procedure.filingOutstanding x.excuse) "File supporting facts under penalty of perjury."]⟩
def closedBusinessRows (src : String) (x : Merchants.Closed) : Plan RegionalEffect :=
  let applies := x.listedEntityBusinessTerminatedDissolvedOrAbandoned
  let closed := applies && x.closure.valid
  let valid := closed && x.actualDepartmentKnowledgeThroughListedMeans.all (fun t => t.valid && x.closure.stamp ≤ t.stamp)
  let r := Merchants.responsibility x
  let timely := valid && (Merchants.served x.determination).any (fun t => t.valid &&
    x.actualDepartmentKnowledgeThroughListedMeans.any (fun d => d.stamp ≤ t.stamp)) && r.noticeWithinClock
  let control := x.unpaid.filter (·.responsibleIncludingWhenDue)
  let proven := control.filter (fun t => t.basisProvedWhileResponsible != .none)
  ⟨src,[regionalRow closed "Personal exposure on supported taxes plus related interest and penalties." ++
      regionalAmount closed r.supportedPersonalAmountCents,
    regionalRow (closed && !control.isEmpty) "Limit to taxes due during the responsibility period.",
    regionalRow (closed && !proven.isEmpty) "Covered reimbursement, consumption or use-tax collection proved.",
    regionalRow (closed && proven.any Merchants.culpable)
      "Intentional, conscious and voluntary failure, with knowledge, authority and ability to pay.",
    regionalRow timely "Determine and collect under Chapters 5 and 6." ++ regionalAmount timely r.amountWithTimelyNoticeCents,
    dueOn valid r.deadline ++ regionalRow (applies && x.otherAgencyInformed.isSome) "Filing elsewhere does not establish CDTFA knowledge." ++
      seek (applies && !timely) "Verify timely service and date of actual knowledge from audit, compliance or business writing."]⟩

inductive ShellRole where
  | officer | manager | partner | beneficialOwner | member | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ShellDebt where
  purchaser : SalesAct.Residence
  role : ShellRole
  asset : SalesAct.Asset
  bought : Date
  provedFirstCAStorageUseOrConsumption : Date
  taxDueOnPurchase : Nat
  paymentToSeller : Nat
  remittanceToDepartmentOrDMV : Nat
  interestAndPenaltiesOnUnpaid : Nat
  actualAuditOrComplianceKnowledge : Date
  service : Merchants.Service
  deriving Repr, ToJson, FromJson
def unpaidShellTax (x : ShellDebt) := x.taxDueOnPurchase-x.paymentToSeller-x.remittanceToDepartmentOrDMV
def liableShell (x : ShellDebt) :=
  let p := x.purchaser
  (p.kind == .closeCorpOrLLC || p.kind == .partnershipLPOrLLP) && p.shellPurposeFound && x.role != .other
def shellUseInYear (x : ShellDebt) :=
  withinProgram x.bought (Procedure.months x.bought 12) x.provedFirstCAStorageUseOrConsumption
def shellExposure (x : ShellDebt) :=
  if liableShell x && x.bought.stamp ≥ 20260930 && shellUseInYear x && unpaidShellTax x > 0
  then unpaidShellTax x + x.interestAndPenaltiesOnUnpaid else 0
def shellDebtRows (src : String) (x : ShellDebt) : Plan RegionalEffect :=
  let amount := shellExposure x
  let k := x.actualAuditOrComplianceKnowledge
  let valid := amount > 0 && k.valid && x.provedFirstCAStorageUseOrConsumption.stamp ≤ k.stamp
  let last := Procedure.months (Merchants.quarterDue k) 36
  let timely := valid && (Merchants.served x.service).any (withinProgram k last)
  ⟨src,[regionalRow (amount > 0) "Personally liable for unpaid tax and its additions." ++
      regionalAmount (amount > 0) amount ++
      seek (x.bought.stamp < 20260930) "SB 1406 effective September 30, 2026. Verify application to an earlier purchase.",
    regionalRow (shellUseInYear x && unpaidShellTax x > 0) "Use within twelve months and remaining nonpayment." ++
      seek (!x.bought.valid || !x.provedFirstCAStorageUseOrConsumption.valid) "Verify vehicle, vessel or aircraft use and purchase.",
    regionalRow timely "May determine and collect under Chapters 5 and 6.",
    dueOn valid last ++ seek (amount > 0 && !timely) "Timely service after actual audit or compliance knowledge unestablished."]⟩
def minorityShellDebt : ShellDebt :=
  ⟨minorityShell.buyer,.beneficialOwner,.vehicle,minorityShell.bought,minorityShell.entered,75000,0,0,8000,⟨2026,12,8⟩,
    .uspsSealedPrepaidRecordAddress ⟨2027,2,1⟩⟩
def successorRequest : SuccessorDemand :=
  ⟨Merchants.takeover 5 true true,.uspsSealedPrepaidRecordAddress ⟨2025,6,1⟩,
    some ⟨2025,7,1⟩,some ⟨2025,8,1⟩,some 3400000,22000,⟨true,true,false,true,false⟩⟩
theorem retail_successor_and_shell :
    successorFinal successorRequest = some (⟨2025,8,31⟩,3400000) ∧
    successorFinal {successorRequest with reconsiderationFiled := some ⟨2025,7,2⟩} = some (⟨2025,7,1⟩,4000000) ∧
    shellExposure minorityShellDebt = 83000 ∧
    shellExposure {minorityShellDebt with purchaser := {minorityShell.buyer with kind := .individual}} = 0 ∧
    shellExposure {minorityShellDebt with remittanceToDepartmentOrDMV := 75000} = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
