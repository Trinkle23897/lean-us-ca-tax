import TaxLaw.DebtReportingTriggers
import TaxLaw.MortgageReconciliation
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
inductive PrescribedForms where
 | neither | onlyA | onlyC | combinedCwithBoxes457 | separateAC
 deriving Repr, ToJson, DecidableEq

def requiredForms : Bool → Bool → Bool → PrescribedForms
 | false,false,_ => .neither
 | true,false,_ => .onlyA
 | false,true,_ => .onlyC
 | true,true,true => .combinedCwithBoxes457
 | true,true,false => .separateAC

structure LoanEvents where
  securityEvent : Option CollateralReport
  release : Option DebtReport
  sameDebtAndDebtorInSameYear : Bool
  combineWhenAllowed : Bool
  residentOrPartYear : Bool
  californiaSource : Bool
  holidays : List Date
  deriving Repr, ToJson, FromJson

structure DischargeBoxes where
  day : Date
  reporter : DebtReporter
  amountCents : Nat
  deriving Repr, ToJson, DecidableEq

def dischargeBoxes (q : DebtReport) : Option DischargeBoxes :=
  (reportDischarge q).map (fun who => ⟨q.discharge,who,q.debtReportableForThisCreditorCents⟩)

structure AcquisitionBoxes where
  day : Date
  governmentOfficer : Bool
  owedCents : Nat
  satisfiedOnAcquisition : Option Nat
  deriving Repr, ToJson, DecidableEq

def acquisitionBoxes (q : CollateralReport) : Option AcquisitionBoxes := do
  guard (needsAcquisition q)
  let day ← effectiveEvent q
  let paid := match q.event with
    | .acquired true => some q.satisfiedCents
    | _ => none
  return ⟨day,q.government,q.debtCents,paid⟩

structure NoticePlan where
  federalForms : PrescribedForms
  californiaCopies : PrescribedForms
  loanFacts : Option AcquisitionBoxes
  cancellation : Option DischargeBoxes
  calendar : Option FilingCalendar
  deriving Repr, ToJson, DecidableEq

def noticePlan (q : LoanEvents) : Option NoticePlan := do
  guard (!q.securityEvent.any fun p =>
    !p.acquisitionOrFirstKnowledge.valid || p.debtCents < p.satisfiedCents)
  guard (!q.release.any fun r => !r.discharge.valid)
  let a := q.securityEvent.bind acquisitionBoxes
  let c := q.release.bind dischargeBoxes
  let both := q.sameDebtAndDebtorInSameYear && q.combineWhenAllowed
  let us := requiredForms a.isSome c.isSome both
  let copy : CaliforniaCopy := ⟨q.residentOrPartYear,q.californiaSource,false⟩
  let ca := requiredForms (requiresCaliforniaCopy "6050J" copy a.isSome)
                          (requiresCaliforniaCopy "6050P" copy c.isSome) both
  let due ← if us = .neither then some none else (filingCalendar q.holidays).map some
  return ⟨us,ca,a,c,due⟩

theorem combined_iff (a c linked elected : Bool) :
    requiredForms a c (linked && elected) = .combinedCwithBoxes457 ↔
       a ∧ c ∧ linked ∧ elected := by
  cases a <;> cases c <;> cases linked <;> cases elected <;> decide

inductive NoticeRequest where
 | forms (facts : LoanEvents)
 | homeReduced (oneLender : DischargingEntity) (day : Date)
    (debtor : Cancellation.Request) (holidays : List Date)
 deriving Repr, ToJson, FromJson

inductive NoticeOutcome where
 | filings (p : NoticePlan)
 | twoReturns (p : NoticePlan) (taxableUS taxableCA homeBasisReduction : Nat) (federalTax californiaTax : Int)
 deriving Repr, ToJson, DecidableEq

-- One personal residence, one principal-only reduction, no other release or
-- collateral event. The tax return and the information return share one amount.
def debtNotice (k : String) (x : NoticeRequest) : Option (Resolution NoticeOutcome) := do
  guard (k=="US:6050J" || k=="US:6050P" || k=="18631")
  match x with
  | .forms q =>
    let plan ← noticePlan q
    return .onlyWhen true (.filings plan) (.filings plan)
  | .homeReduced lender day q holidays =>
    let d := q.ledger.debt
    guard (k != "US:6050J" && day.valid && day.year==2025 && d.year==2025 &&
      !Cancellation.court d && d.deductibleIfPaid==0)
    let .residence _ := d.purpose | none
    let res ← (Cancellation.complete q).toOption
    let event : DebtReport := ⟨lender,.ordinaryIdentifiableEvent,day,d.cancellation*100,false⟩
    let plan ← noticePlan ⟨none,some event,false,false,true,false,holidays⟩
    let v := NoticeOutcome.twoReturns plan res.federal.finding.taxable res.state.finding.taxable
             res.federal.homeReduction res.owner.federal.line.netTax res.owner.california.netTax
    return .onlyWhen true (.filings plan) v

theorem borrower_and_lender_reconcile (lender : DischargingEntity) (day : Date)
   (q : Cancellation.Request) (holidays : List Date) (plan : NoticePlan)
   (home : Cancellation.Mortgage) (r : Cancellation.Total)
   (purpose : q.ledger.debt.purpose = .residence home)
   (principal : q.ledger.debt.deductibleIfPaid = 0)
   (outsideCourt : Cancellation.court q.ledger.debt = false)
   (dateOK : day.valid) (y : day.year = 2025) (taxYear : q.ledger.debt.year = 2025)
   (calculated : Cancellation.complete q = .ok r)
   (forms : noticePlan ⟨none,some ⟨lender,.ordinaryIdentifiableEvent,day,
      q.ledger.debt.cancellation*100,false⟩,false,false,true,false,holidays⟩ = some plan) :
    resolve (debtNotice "US:6050P") (.homeReduced lender day q holidays) =
       some (.twoReturns plan r.federal.finding.taxable r.state.finding.taxable
          r.federal.homeReduction r.owner.federal.line.netTax r.owner.california.netTax) ∧
    Personal.calculate (ExclusionLaw.updatedDebt q r.federal r.state) = .ok r.owner := by
  refine ⟨?_,(ExclusionLaw.debt_pair q r calculated).2.2.2⟩
  have diff : ("US:6050P" != "US:6050J") = true := by decide
  simp [resolve,debtNotice,purpose,principal,outsideCourt,dateOK,y,taxYear,diff,calculated,
    forms,guard,Except.toOption,Resolution.onlyWhen]
  rfl

def distressed (reductionCents : Nat) (personalGoods : Bool) : LoanEvents :=
  let day : Date := ⟨2025,12,17⟩
  let a : CollateralReport := ⟨true,true,false,personalGoods,false,false,false,false,
       day,.acquired true,930000,930000-reductionCents⟩
  let c : DebtReport := ⟨.creditUnion,.ordinaryIdentifiableEvent,day,reductionCents,false⟩
  ⟨some a,some c,true,true,false,true,[]⟩

def homeWorkout (insolvencyElection : Bool) : NoticeRequest :=
  .homeReduced .financialInstitution581or591 ⟨2025,12,17⟩
    (ExclusionLaw.retainedHome insolvencyElection) []

theorem one_cent_changes_forms :
    (noticePlan (distressed 59999 false)).map NoticePlan.federalForms=some .onlyA ∧
    (noticePlan (distressed 60000 false)).map NoticePlan.californiaCopies=some .combinedCwithBoxes457 ∧
    (noticePlan (distressed 60000 true)).map NoticePlan.federalForms=some .onlyC := by decide +kernel

theorem borrower_result (k : String) (x : NoticeRequest) (v : NoticeOutcome) :
    resolve (debtNotice k) x=some v ↔ permits (debtNotice k) x v :=
  prescribed_effect (debtNotice k) x v
end TaxLaw.RealEstateLaw
