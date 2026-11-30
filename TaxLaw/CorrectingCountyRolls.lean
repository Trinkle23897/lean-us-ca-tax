import TaxLaw.WrongProperty
import TaxLaw.PropertySaleFunds

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RollDelegation where
  officerOrCommittee : CountyClaimOfficer
  constitutionalBoardDuty : Bool
  legalAdviserRequests : Bool
  resolutionWaives : Bool
  deriving Repr, ToJson, FromJson
def delegationOnRoll (src : String) (p : RollDelegation) : Plan RegionalEffect :=
  let c := p.officerOrCommittee
  let ok := claimOfficer c && !p.constitutionalBoardDuty
  ⟨src,[regionalRow ok "Officer or designated committee may perform authorized act.",
    regionalRow (ok && p.legalAdviserRequests && p.resolutionWaives) "Written legal consent waived.",
    parcelTest (c.enumeratesThisAct && c.rulesAndProcedures),regionalRow ok "Auditor records each act.",
    regionalRow (ok && c.boardReview) "Board review." ++ regionalRow (ok && c.periodicReports) "Report periodically."]⟩
structure HistoricLevy where
  levied : Date
  coerced : Bool
  protested : Bool
  publicBudgetOrRateError : Bool
  laterLevyReduced : Bool
  spentAppropriatedOrAppliedPublicly : Bool
  deriving Repr, ToJson, FromJson
def historicRefundBar (src : String) (p : HistoricLevy) : Plan RegionalEffect :=
  let barred := p.levied.valid && p.levied.year<1939 && !p.coerced && p.publicBudgetOrRateError &&
    (p.laterLevyReduced || p.spentAppropriatedOrAppliedPublicly)
  ⟨src,[regionalRow barred "Bar Chapter 5 refund and commencement or continuation of recovery suit.",
    regionalRow (p.protested && !p.coerced) "Voluntary despite protest."]⟩
structure ParcelDeclaration where
  directChangeEffective : Date
  delinquency : Date
  filed : Date
  localActualOrThreatenedIllegalTax : Bool
  valuation : Bool
  rate : Bool
  boardRule : Bool
  inSitusSuperiorCourt : Bool
  namedAssessor : Bool
  namedAuditorController : Bool
  namedBoard : Bool
  deriving Repr, ToJson, FromJson
def declarationRows (src : String) (p : ParcelDeclaration) : Plan RegionalEffect :=
  let parties := (!p.valuation || p.namedAssessor) && (!p.rate || p.namedAuditorController) && (!p.boardRule || p.namedBoard)
  let valid := p.filed.valid && p.delinquency.valid && p.directChangeEffective.valid
  let can := valid && RollRepair.declaratory p.localActualOrThreatenedIllegalTax
    (parties && p.inSitusSuperiorCourt) p.directChangeEffective p.delinquency p.filed
  ⟨src,[dueOn valid (California.Statute.plusDays 30 p.delinquency) ++ regionalRow can "Sue for declaration in county superior court.",
    regionalRow p.valuation "Name assessor." ++ regionalRow p.rate "Name auditor-controller." ++
    regionalRow p.boardRule "Name BOE." ++ regionalRow can "Relief limited to declaration of invalidity.",
    regionalRow true "Assessment, payment and collection continue.",dueOn valid (Procedure.months p.directChangeEffective 12),
    regionalRow can "Use writ of mandate procedure."]⟩

structure RollAdjustment where
  increase : RollRepair.Increased
  transferTaxWithoutLienOrCharge : Bool
  afterLienAndCollectorApproved : Bool
  decreaseEntitlesRefund : Bool
  notice : Option Date
  filed : Option Date
  unpaidIncrease : Bool
  calamityDestroyedPendingRoll : Bool
  reconstructed : Bool
  declaredDefault : Option Date
  verifiedWrittenEvidence : Bool
  boardDirective : Bool
  assessorFindsOtherSecurity : Bool
  stateAssessed : Bool
  deriving Repr, ToJson, FromJson
def adjustmentRows (src : String) (p : RollAdjustment) : Plan RegionalEffect :=
  let x := p.increase
  let day := x.correctedOn
  let first := x.assessedOn
  let base := paidByDate day (some first)
  let (ordinary,audit) := match x.reason with | .ordinary a => (true,a) | _ => (false,none)
  let reported := match x.reason with | .unreported441 _ => true | _ => false
  let decline := match x.reason with | .soleOmittedDeclineForRealOrCoveredHome => true | _ => false
  let valid := base && audit.all (withinProgram first day)
  let timely := valid && RollRepair.timely first day x.reason
  let listed := ordinary || reported || decline
  let transfer := x.originalSecured && p.transferTaxWithoutLienOrCharge
  let shield := RollRepair.noNewLien x.originalSecured x.interveningBonaFideTransferOrEncumbrance
  let tax := (x.mistakenlyOmittedValueCents : Rat)*x.ratioYearOfErrorPPM*x.rateYearOfErrorPPM/1000000000000
  let higher := timely && (ordinary || reported) && x.ordinaryLocalCorrectionNoticesDatesAndRatioVerified && tax>0
  let destroyed := day.valid && p.calamityDestroyedPendingRoll && p.reconstructed && p.declaredDefault.all Date.valid &&
    !paidByDate day p.declaredDefault
  let proof := transfer && p.verifiedWrittenEvidence
  let order := proof && p.boardDirective
  let unsecured := order && !p.assessorFindsOtherSecurity
  let notify := p.notice.getD day
  let refund := p.decreaseEntitlesRefund
  let rows := match src with
    | "4831" => [regionalRow (timely && listed) "Local roll correction permitted.",
      dueOn (valid && ordinary) (Procedure.months first 48),
      regionalRow reported "Four-year bar inapplicable to §441 nonreporting escape. Verify separate assessment limitation.",
      dueOn (valid && ordinary && audit.isSome) (Procedure.months (audit.getD first) 6),dueOn (valid && decline) (Procedure.months first 12),
      regionalRow transfer "May transfer to same year unsecured roll. Collect delinquent with §5090 penalties. Limitations begin on transfer."]
    | "4836" => [regionalRow refund "Auditor processes or writes of entitlement and §5097 claim within 60 days." ++
      dueOn (refund && p.notice.any Date.valid) (California.Statute.plusDays 60 notify) ++
      regionalRow (refund && p.notice.any Date.valid && p.filed.any (fun d => d.valid && DefaultSale.noticeWindow 0 60 notify d)) "Claim deemed timely.",
      regionalRow p.unpaidIncrease "Assessor gives §1605 review and §4986 cancellation instructions."]
    | "4836.5" => [measured higher tax ++ regionalRow higher "Use error-year ratio and rate. Collect normally on current assessment roll." ++
      regionalRow (higher && p.afterLienAndCollectorApproved) "May add to roll in collection." ++
      regionalRow (higher && shield) "No new property lien. Use unsecured roll against original assessee.",
      regionalRow (higher && (shield || !x.originalSecured)) "Identify correction by account or parcel, year and Code section on roll or referenced document."]
    | "4838" => [parcelTest destroyed,regionalRow destroyed "Send certified correction to collector, auditor and Controller.",
      regionalRow destroyed "Record date and nature opposite parcel."]
    | _ => [regionalRow proof "Assessor sends evidence and cancellation to auditor." ++ regionalRow order "Cancel mistaken secured entry.",
      regionalRow (order && p.assessorFindsOtherSecurity) "Reenter as lien on sufficient real property.",parcelTest unsecured,
      regionalRow (unsecured && p.stateAssessed) "Reenter secured roll.",regionalRow (unsecured && !p.stateAssessed) "Reenter unsecured roll."]
  ⟨src,rows⟩
def adjustmentAudit : RollAdjustment :=
  ⟨⟨.ordinary (some ⟨2025,1,31⟩),⟨2020,7,1⟩,⟨2025,7,31⟩,9500000,1000000,12345,true,true,true⟩,
    true,true,false,none,none,true,true,true,none,true,true,false,true⟩
def republicationRows (src : String) (p : Date × Date × Date × Nat × Bool) : Plan RegionalEffect :=
  let (originalEnd,discovered,reissued,days,materialAdverse) := p
  let limit := California.Statute.plusDays 60 originalEnd
  let can := originalEnd.valid && originalEnd.stamp<discovered.stamp && withinProgram discovered limit reissued && !materialAdverse
  ⟨src,[dueOn originalEnd.valid limit ++ regionalRow can "May republish.",regionalRow (can && days≥7) "Minimum week satisfied."]⟩

structure AppealPenalty where
  authorizedByBoard : Bool
  auditorApproved : Bool
  collectorApproved : Bool
  applicationFiled : Date
  pendingAtEffectiveDate : Bool
  change1646_1 : Bool
  informal51 : Bool
  unpaidWhilePending : Bool
  rollValue : Nat
  finalValue : Nat
  finalTax : Nat
  noticeMailedOrPresented : Date
  credits : List (Date × Nat)
  deriving Repr, ToJson, FromJson
def appealPaidBy (x : AppealPenalty) (limit : Date) :=
  ((x.credits.filter fun p => paidByDate limit (some p.1)).map Prod.snd).sum
def appealPenaltyRows (src : String) (x : AppealPenalty) : Plan RegionalEffect :=
  let informal := src=="4985.5"
  let effective := if informal then 20130101 else 19940927
  let authorized := x.authorizedByBoard && x.auditorApproved && x.collectorApproved
  let covered := x.applicationFiled.valid && (x.pendingAtEffectiveDate || x.applicationFiled.stamp≥effective)
  let ok := authorized && covered && x.informal51==informal && x.change1646_1 && x.unpaidWhilePending
  let date := if informal then x.applicationFiled else x.noticeMailedOrPresented
  let endOn := California.Statute.plusDays (if informal then 30 else 60) date
  let paid := appealPaidBy x endOn
  let waive := ok && date.valid && RollRepair.relief80 x.finalTax paid
  let notice := if informal then regionalRow authorized "Collector notifies all tax bill recipients."
    else regionalRow (authorized && covered && !x.informal51) "County equalization or appeals board mails requirements or presents on filing to affected taxpayers."
  ⟨src,[regionalRow ok "Penalty relief limited to value reduction." ++ regionalAmount ok (x.rollValue-x.finalValue),
    if informal then parcelTest covered else notice,
    dueOn (ok && date.valid) endOn ++ regionalRow waive "Accept remaining tax without penalty or interest." ++ regionalAmount waive (x.finalTax-paid),
    if informal then notice else parcelTest covered,parcelTest authorized]⟩
def appealEighty (informal : Bool) : AppealPenalty :=
  ⟨true,true,true,⟨2025,9,1⟩,false,true,informal,true,15000000,10000000,100000,⟨2025,9,5⟩,
    [(⟨2025,10,1⟩,79999),(⟨2025,10,2⟩,1)]⟩
theorem informal_and_formal_clocks :
    RollRepair.relief80 100000 (appealPaidBy (appealEighty true) ⟨2025,10,1⟩) = false ∧
    RollRepair.relief80 100000 (appealPaidBy (appealEighty false) ⟨2025,11,4⟩) = true := by decide +kernel
end TaxLaw.StateProcedureLaw
