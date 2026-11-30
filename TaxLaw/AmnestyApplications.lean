import TaxLaw.FranchiseRightsAdministration
import TaxLaw.AmnestyFollowupDay

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

def withinProgram (first last d : Date) :=
  first.valid && last.valid && d.valid && first.stamp ≤ d.stamp && d.stamp ≤ last.stamp
def paidByDate (last : Date) (paid : Option Date) :=
  last.valid && paid.any (fun d => d.valid && d.stamp ≤ last.stamp)

structure ProgramInstallment where
  signedWithBoard : Date
  lastDue : Date
  lastPaid : Option Date
  includesPrescribedInterest : Bool
  anyDefault : Bool
  boardFindsReasonableCause : Bool
  boardFindsNoWillfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def validHistoricalPlan (a : ProgramInstallment) (limit : Option Date) :=
  a.includesPrescribedInterest && a.signedWithBoard.valid && a.lastDue.valid &&
    a.signedWithBoard.stamp ≤ a.lastDue.stamp && limit.all (fun d => d.valid && a.lastDue.stamp ≤ d.stamp)
def planPaidWithin (a : ProgramInstallment) (limit : Option Date) :=
  a.lastPaid.any (fun d => d.valid && a.signedWithBoard.stamp ≤ d.stamp &&
    limit.all (fun t => t.valid && d.stamp ≤ t.stamp))
def planDefault (a : ProgramInstallment) :=
  a.anyDefault || !planPaidWithin a (some a.lastDue)

inductive AmnestyItem where
  | omittedReturn | understatement | assessedOrProposedUnpaid | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure ProgramFiling where
  begins : Date
  liability : AmnestyItem
  completedOriginal : Option Date
  completedAmendment : Option Date
  deriving Repr, ToJson, FromJson
structure RemissionApplication where
  authorizedAlternative : Option (Date × Date)
  part : Nat
  applicationFiled : Date
  electsOnCompletedPrescribedFormUnderPerjury : Bool
  filedTitle11 : Bool
  bankruptcyCourtOrderSubmitted : Bool
  requestedPeriod : ProgramFiling
  otherRequiredPeriods : List ProgramFiling
  allRelevantPeriodsListed : Bool
  salesLiabilityDueAndPayable : Bool
  allRequestedTaxesInterestAndProposalPortionsPaid : Option Date
  amnestyNoticeMailed : Option Date
  installmentApplied : Option Date
  agreement : Option ProgramInstallment
  complaintNoticeAtSnapshot : Bool
  investigationAtSnapshot : Bool
  mailedInvestigationNoticeAtSnapshot : Bool
  courtCaseStartedAtSnapshot : Bool
  omittedShelterReportableUnderVCIorIRS2003_11 : Bool
  priorUnpaidPenaltyOnItem : Nat
  priorUnpaidFeeOnItem : Nat
  paymentBeforeRequest : Bool
  amnestyPayment : Bool
  boardDeficiency : Option Date
  uponReturnFiledForProgram : Bool
  originalOrAmendedTaxShown : Nat
  correctTax : Nat
  ordinaryDeficiencyPenaltyCents : Nat
  deriving Repr, ToJson, FromJson
def remissionInterval (p : RemissionApplication) : Date × Date :=
  p.authorizedAlternative.getD (⟨2005,2,1⟩,⟨2005,3,31⟩)
def validAmnestyPeriod (p : RemissionApplication) :=
  let (a,b) := remissionInterval p
  a.valid && b.valid && a.stamp ≤ b.stamp && b.stamp ≤ 20050630
def remediationBy (p : RemissionApplication) := amnestyFollowup (remissionInterval p).2
def remissionEligibleYear (income : Bool) (p : RemissionApplication) :=
  let item := p.requestedPeriod
  validAmnestyPeriod p && item.begins.valid && item.begins.year < 2003 &&
    (if income then [10,11].contains p.part else p.part == 1 && p.salesLiabilityDueAndPayable)
def criminalSnapshotBar (income : Bool) (p : RemissionApplication) :=
  p.complaintNoticeAtSnapshot || p.courtCaseStartedAtSnapshot ||
    (if income then p.investigationAtSnapshot else p.mailedInvestigationNoticeAtSnapshot)
def validRemissionRequest (p : RemissionApplication) :=
  let (a,b) := remissionInterval p
  validAmnestyPeriod p && withinProgram a b p.applicationFiled &&
    p.electsOnCompletedPrescribedFormUnderPerjury && (!p.filedTitle11 || p.bankruptcyCourtOrderSubmitted)
def amnestyReturns (p : RemissionApplication) :=
  p.allRelevantPeriodsListed && (p.requestedPeriod :: p.otherRequiredPeriods).all (fun f =>
    let timely := withinProgram f.begins (remediationBy p)
    f.begins.valid && (f.liability != .omittedReturn || f.completedOriginal.any timely) &&
    (f.liability != .understatement || f.completedAmendment.any timely))
def noticePayment2005 (p : RemissionApplication) :=
  p.amnestyNoticeMailed.any (fun d => d.valid && p.applicationFiled.stamp ≤ d.stamp &&
    p.allRequestedTaxesInterestAndProposalPortionsPaid.any (withinProgram d (plusDays 15 d)))
def paidAmnesty (income : Bool) (p : RemissionApplication) :=
  paidByDate (remediationBy p) p.allRequestedTaxesInterestAndProposalPortionsPaid ||
    (income && noticePayment2005 p)
def appliedForPlan (p : RemissionApplication) :=
  p.installmentApplied.any (withinProgram (remissionInterval p).1 (remediationBy p))
def endOfAmnestyPlan : Option Date := some ⟨2006,6,30⟩
def approvedAmnestyPlan (p : RemissionApplication) :=
  appliedForPlan p && p.agreement.any (fun a => validHistoricalPlan a endOfAmnestyPlan &&
    p.installmentApplied.any (·.stamp ≤ a.signedWithBoard.stamp))
def planExcuse (income : Bool) (a : ProgramInstallment) :=
  a.boardFindsReasonableCause && (!income || a.boardFindsNoWillfulNeglect)
def revokesWaiver (income : Bool) (p : RemissionApplication) :=
  approvedAmnestyPlan p && p.agreement.any (fun a =>
    !planPaidWithin a endOfAmnestyPlan || (planDefault a && !planExcuse income a))
def remissionEnrollment (income : Bool) (p : RemissionApplication) :=
  remissionEligibleYear income p && validRemissionRequest p && amnestyReturns p &&
    (paidAmnesty income p || appliedForPlan p) && !(income && criminalSnapshotBar income p)
def amnestyUnderlyingOmission (p : RemissionApplication) :=
  p.requestedPeriod.liability == .omittedReturn || p.requestedPeriod.liability == .understatement
def protectedRemission (income : Bool) (p : RemissionApplication) :=
  remissionEnrollment income p && (paidAmnesty income p || approvedAmnestyPlan p) &&
    p.requestedPeriod.liability != .other && !criminalSnapshotBar income p &&
    !(income && amnestyUnderlyingOmission p && p.omittedShelterReportableUnderVCIorIRS2003_11)
def forgivenAmnestyCents (income : Bool) (p : RemissionApplication) :=
  if protectedRemission income p && !revokesWaiver income p then
    p.priorUnpaidPenaltyOnItem + (if income then p.priorUnpaidFeeOnItem else 0) else 0
def noAmnestyCharge (income : Bool) (p : RemissionApplication) :=
  protectedRemission income p && (income || amnestyUnderlyingOmission p)
def remissionBarRows (src : String) (p : RemissionApplication) : Plan Effect :=
  let income := src == "19732"
  let row := directRow
  let covered := protectedRemission income p
  let bars := criminalSnapshotBar income p
  let first := [
    row (remissionEnrollment income p) "Application, cure and payment or installment request requirements satisfied." ++
      [clause (appliedForPlan p && !approvedAmnestyPlan p && !paidAmnesty income p) False (.review "Confirm grant and terms before relying on a waiver.")],
    row (covered && !revokesWaiver income p) (if income then "Waive related unpaid penalties and fees within the protected amount." else "Waive penalties for protected omissions or nonpayment.") ++
      row (covered && revokesWaiver income p) "Installment failure nullifies the monetary waiver." ++
      [clause covered False (.cents (forgivenAmnestyCents income p))],
    row (noAmnestyCharge income p) "Bar criminal action for this covered prior violation."]
  let previouslyPaid := row p.paymentBeforeRequest (if income then
    "Previously paid fees or penalties cannot be credited or refunded." else "Previously paid penalties cannot be credited or refunded.")
  let exclusions := if income then [
    row bars "Chapter excluded for this violation as of February 1, 2005.",
    row p.complaintNoticeAtSnapshot "Notice by filed criminal complaint.",
    row p.investigationAtSnapshot "Criminal investigation.",
    row p.courtCaseStartedAtSnapshot "Court proceeding already initiated.",
    row (amnestyUnderlyingOmission p && p.omittedShelterReportableUnderVCIorIRS2003_11)
      "Exclude the omitted shelter portion reportable through either specified initiative.",
    previouslyPaid,row p.amnestyPayment "No refund or credit claim for an amnesty payment."]
    else [row bars "Complaint notice, mailed investigation notice or court proceeding as of first program day excludes this violation.",previouslyPaid]
  ⟨src,first ++ exclusions⟩
def amnestyIn2005 (income : Bool) : RemissionApplication :=
  ⟨none,if income then 10 else 1,⟨2005,3,31⟩,true,false,false,
    ⟨⟨2002,1,1⟩,.understatement,none,some ⟨2005,5,31⟩⟩,[],true,true,some ⟨2005,5,31⟩,
    none,none,none,false,false,false,false,false,45000,5200,false,true,
    some ⟨2005,10,4⟩,true,330000,340000,1000⟩
theorem amnesty_omission_and_nonpayment :
    let income := amnestyIn2005 true
    let sales := amnestyIn2005 false
    let unpaid := {sales.requestedPeriod with liability := .assessedOrProposedUnpaid}
    forgivenAmnestyCents true income = 50200 ∧ forgivenAmnestyCents false sales = 45000 ∧
    !noAmnestyCharge false {sales with requestedPeriod := unpaid} ∧
    noAmnestyCharge true {income with requestedPeriod := unpaid} ∧
    !protectedRemission true {income with investigationAtSnapshot := true} ∧
    protectedRemission false {sales with investigationAtSnapshot := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
