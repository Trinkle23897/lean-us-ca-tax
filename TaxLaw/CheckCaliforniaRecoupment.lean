import TaxLaw.CheckCaliforniaMistakenRefund
import TaxLaw.SalesRefund

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck
open Procedure (monthEndAfter quarterEnd months)

inductive CivilPlaintiff where
  | controllerForPeopleInSacramento | administeringAgencyForPeopleInSacramento
  | controllerForStateThroughAttorneyGeneralInCaliforniaCountyWithAGOffice
  deriving Repr, DecidableEq, ToJson

structure ErrorHistory where
  error : RefundError
  transferred : Date
  controllerWarrant : Option Date
  excessCertifiedToController : Option Date
  fraud : Bool
  action : Date
  deriving Repr, ToJson, FromJson

structure RecoupmentRoutes where
  maximumPrincipalCents : Nat
  maySueInCompetentCourt : CivilPlaintiff
  administeringAgencyMayAlternativelyRecover : Bool
  nominalLastDeficiencyDate : Option Date
  availableDeficiencyArticlesStartingAt : List String
  deriving Repr, DecidableEq, ToJson

def plaintiff (p : Account) : CivilPlaintiff :=
  if p == .insurance then .controllerForStateThroughAttorneyGeneralInCaliforniaCountyWithAGOffice
  else if [Account.useFuel,.diesel,.emergencyPhone,.energy,.cigarettes].contains p then
    .administeringAgencyForPeopleInSacramento
  else .controllerForPeopleInSacramento

def plaintiffLaw (p : Account) : CivilPlaintiff → Prop
  | .controllerForStateThroughAttorneyGeneralInCaliforniaCountyWithAGOffice => p = .insurance
  | .administeringAgencyForPeopleInSacramento => p ∈ [Account.cigarettes,.energy,.emergencyPhone,.diesel,.useFuel]
  | .controllerForPeopleInSacramento => p ∉ [Account.cigarettes,.energy,.emergencyPhone,.diesel,.useFuel,.insurance]

theorem plaintiff_agrees (p : Account) (a : CivilPlaintiff) : plaintiff p = a ↔ plaintiffLaw p a := by
  cases a <;> simp [plaintiff,plaintiffLaw] <;> grind

/-- Sales tax measures from the quarter of certification, including when
    approval, certification and the warrant fall in different quarters. -/
def clockEvidence (p : Account) (x : ErrorHistory) : Option Date :=
  if p == .sales then x.excessCertifiedToController
  else if x.error.transfer == .allowedCredit then some x.transferred else x.controllerWarrant

def measuredDeadline (p : Account) (d : Date) : Date :=
  months (if p == .sales then monthEndAfter (quarterEnd d) 1 else d) 36

def recoveryLimit (p : Account) (x : ErrorHistory) : Option Date :=
  if p == .insurance || x.fraud then none else (clockEvidence p x).map (measuredDeadline p)

def limitingDate (p : Account) (x : ErrorHistory) (last : Date) : Prop :=
  ¬x.fraud ∧ p ≠ .insurance ∧
    ((p = .sales ∧ ∃ d, x.excessCertifiedToController = some d ∧
        months (monthEndAfter (quarterEnd d) 1) 36 = last) ∨
     (p ≠ .sales ∧ ((x.error.transfer = .allowedCredit ∧ months x.transferred 36 = last) ∨
       (x.error.transfer ≠ .allowedCredit ∧ ∃ d, x.controllerWarrant = some d ∧ months d 36 = last))))

theorem recoveryLimit_agrees (p : Account) (x : ErrorHistory) (last : Date) :
    recoveryLimit p x = some last ↔ limitingDate p x last := by
  by_cases h : p = .sales
  · simp [recoveryLimit,limitingDate,clockEvidence,measuredDeadline,h]
  · by_cases k : x.error.transfer = .allowedCredit <;>
      simp [recoveryLimit,limitingDate,clockEvidence,measuredDeadline,h,k,and_assoc,and_left_comm]

def recoupRun (p : Account) (articles : List String) (x : ErrorHistory) : Outcome RecoupmentRoutes :=
  let e := x.error
  let applicable := e.account == p && e.transfer != .requestedOnly &&
    e.transferredCents > e.correctlyPayableCents && x.action.year == 2025
  let dates := x.transferred.valid && x.action.valid && x.transferred.stamp ≤ x.action.stamp &&
    (p == .insurance || x.fraud ||
      (clockEvidence p x).any (fun d => d.valid && d.stamp ≤ x.action.stamp))
  let last := recoveryLimit p x
  let methods := if p == .insurance || last.any (fun d => d.stamp < x.action.stamp) then [] else articles
  recordWhen applicable dates "Transfer, action and applicable certification, warrant or credit dates"
    ⟨e.transferredCents - e.correctlyPayableCents,plaintiff p,p != .insurance,last,methods⟩

def recoupLaw (p : Account) (articles : List String) (x : ErrorHistory) : Outcome RecoupmentRoutes → Prop :=
  let e := x.error
  recordLaw (x.action.year = 2025 ∧ e.account = p ∧ e.correctlyPayableCents < e.transferredCents ∧
    (e.transfer = .paidRefund ∨ e.transfer = .allowedCredit))
    (x.transferred.stamp ≤ x.action.stamp ∧ x.transferred.valid ∧ x.action.valid ∧
     (p ≠ .insurance → ¬x.fraud → ∃ d, clockEvidence p x = some d ∧ d.valid ∧ d.stamp ≤ x.action.stamp))
    "Transfer, action and applicable certification, warrant or credit dates" fun r =>
      let unavailable := p = .insurance ∨ ∃ last, limitingDate p x last ∧ x.action.stamp > last.stamp
      r.maximumPrincipalCents + min e.transferredCents e.correctlyPayableCents = e.transferredCents ∧
      plaintiffLaw p r.maySueInCompetentCourt ∧ (r.administeringAgencyMayAlternativelyRecover ↔ p ≠ .insurance) ∧
      (∀ d, r.nominalLastDeficiencyDate = some d ↔ limitingDate p x d) ∧
      (unavailable → r.availableDeficiencyArticlesStartingAt = []) ∧
      (¬unavailable → r.availableDeficiencyArticlesStartingAt = articles)

theorem recoup_agrees (p : Account) (articles : List String) (x : ErrorHistory) (y : Outcome RecoupmentRoutes) :
    recoupRun p articles x = y ↔ recoupLaw p articles x y := by
  apply record_agrees
  · cases x.error.transfer <;> simp <;> grind
  · cases clockEvidence p x <;> simp <;> grind
  · rintro ⟨n,a,b,d,m⟩
    rw [RecoupmentRoutes.mk.injEq,bool_equivalence _ b,option_iff_some]
    simp only [← plaintiff_agrees,← recoveryLimit_agrees]
    cases recoveryLimit p x <;> simp <;> grind

def certificationExample (p : Account) : ErrorHistory :=
  ⟨⟨p,.paidRefund,19500,9500⟩,⟨2022,4,15⟩,some ⟨2022,4,14⟩,some ⟨2022,3,31⟩,false,⟨2025,4,30⟩⟩

def recoverErroneous (p : Account) (articles : List String) : Rule :=
  rule (recoupLaw p articles) (recoupRun p articles) (recoup_agrees p articles) (certificationExample p)

theorem refund_clocks_and_fraud :
    let x := certificationExample .sales
    recoupRun .sales ["6481","6536"] x =
      .ordinary ⟨10000,.controllerForPeopleInSacramento,true,some ⟨2025,4,30⟩,["6481","6536"]⟩ ∧
    recoupRun .sales ["6481","6536"] {x with action := ⟨2025,5,1⟩} =
      .ordinary ⟨10000,.controllerForPeopleInSacramento,true,some ⟨2025,4,30⟩,[]⟩ ∧
    recoveryLimit .diesel x = some ⟨2025,4,14⟩ ∧
    recoveryLimit .diesel {x with fraud := true} = none := by decide +kernel

end TaxLaw.CheckCalifornia
