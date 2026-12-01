import TaxLaw.CheckCorporateStatePresence
import TaxLaw.CheckCorporatePredecessor
import TaxLaw.ClosingRegistration

namespace TaxLaw.CheckCorporate.PartnershipDates
open Lean StatutoryCheck
open California (Date)
open MembersLaw (FinalRecord)

inductive Partnership where
  | lp (persons generalPartners limitedPartners : Nat)
  | domesticLLP | foreignLLP | other
  deriving Repr, ToJson, FromJson, DecidableEq

def formMatches (llp : Bool) : Partnership → Bool
  | .lp p g l => !llp && p ≥ 2 && g > 0 && l > 0
  | .domesticLLP | .foreignLLP => llp
  | .other => false

def Constituted (llp : Bool) (p : Partnership) :=
  (llp ∧ (p = .domesticLLP ∨ p = .foreignLLP)) ∨
  (¬llp ∧ ∃ n g l, p = .lp n g l ∧ 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ l)

theorem partnership_form (llp : Bool) (p : Partnership) : formMatches llp p ↔ Constituted llp p := by
  cases p <;> simp [formMatches,Constituted] <;> grind

inductive Stop where
  | certificateOfCancellation | noticeOfCessation | withdrawal | dissolvedAndFinallyWoundUp
  deriving Repr, ToJson, FromJson, DecidableEq

structure Registration where
  filed : Date
  stop : Option (Stop × Date)
  deriving Repr, ToJson, FromJson

def accepted (llp foreign : Bool) : Stop → Bool
  | .certificateOfCancellation => !llp
  | .noticeOfCessation | .dissolvedAndFinallyWoundUp => llp
  | .withdrawal => foreign && llp

def registrationOK (llp foreign : Bool) (x : Registration) :=
  x.filed.valid && x.stop.all (fun e => accepted llp foreign e.1 && e.2.valid && x.filed.stamp ≤ e.2.stamp)

def overlaps (p : Dates) (x : Registration) :=
  x.filed.stamp ≤ p.last.stamp && x.stop.all (fun e => p.first.stamp ≤ e.2.stamp)

def InForce (p : Dates) (x : Registration) :=
  x.filed.stamp ≤ p.last.stamp ∧ ∀ e, x.stop = some e → p.first.stamp ≤ e.2.stamp

theorem partial_tax_year (p : Dates) (x : Registration) : overlaps p x ↔ InForce p x := by
  cases h : x.stop <;> simp [overlaps,InForce,h]

/-- Section 17935(e), separate from the ordinary final-return rule. -/
structure Dissolution where
  ceasedBusiness : Date
  ftbFinalReturnPeriodEnded : Date
  dissolved15623 : Date
  cancellation15623 : Option Date
  applicableDeficiencyOrTaxDueMailing : Option Date
  deriving Repr, ToJson, FromJson

def oldFiled (h : Dissolution) :=
  h.ceasedBusiness.valid && h.ftbFinalReturnPeriodEnded.valid && h.dissolved15623.valid &&
    h.cancellation15623.all (fun d => d.valid && h.dissolved15623.stamp ≤ d.stamp) &&
    h.applicableDeficiencyOrTaxDueMailing.all Date.valid

def oldLP (h : Dissolution) :=
  h.ceasedBusiness.stamp < 19970101 && h.ftbFinalReturnPeriodEnded.stamp < 19970101 &&
  h.dissolved15623.stamp < 19970101 && h.cancellation15623.any (fun d =>
    h.applicableDeficiencyOrTaxDueMailing.all (fun n => n.stamp ≤ 20010101 || civilDay d ≤ civilDay n+60))

def Dissolved (h : Dissolution) :=
  h.dissolved15623.stamp < 19970101 ∧ h.ceasedBusiness.stamp < 19970101 ∧
  h.ftbFinalReturnPeriodEnded.stamp < 19970101 ∧
  ∃ d, h.cancellation15623 = some d ∧ ∀ n, h.applicableDeficiencyOrTaxDueMailing = some n →
    20010101 < n.stamp → civilDay d - civilDay n ≤ 60

theorem legacy_release (h : Dissolution) : oldLP h ↔ Dissolved h := by
  cases c : h.cancellation15623 <;> cases m : h.applicableDeficiencyOrTaxDueMailing <;>
    simp [oldLP,Dissolved,c,m] <;> grind

structure Account where
  period : Dates
  firm : Partnership
  contacts : EnterpriseLaw.Nexus
  filingRequired18633 : Bool
  registrations : List Registration
  finalReturnForPrecedingYear : Option FinalRecord
  dissolutionBefore1997 : Option Dissolution
  thisReturnDesignatedFinal : Bool
  adjustedPaymentDeadline : Date
  deriving Repr, ToJson, FromJson

def taxForm (llp : Bool) : StateOwner.Form := if llp then .llp else .lp
def usualDue (q : Account) : Date := { ISO.afterMonths q.period.last 3 with day := 15 }
def records (llp : Bool) (q : Account) :=
  q.period.ordered && salesYear q.period.first && EnterpriseLaw.completeRows q.contacts &&
  q.registrations.all (registrationOK llp (q.firm == .foreignLLP)) &&
  q.finalReturnForPrecedingYear.all (MembersLaw.lastComplete (taxForm llp)) &&
  q.dissolutionBefore1997.all oldFiled && q.adjustedPaymentDeadline.valid &&
  (usualDue q).stamp ≤ q.adjustedPaymentDeadline.stamp

def registered (q : Account) := q.registrations.any (overlaps q.period)
def connected (q : Account) :=
  registered q || (q.filingRequired18633 && (EnterpriseLaw.createReport q.contacts).doingUnder23101)

def OwesFromContact (q : Account) :=
  (EnterpriseLaw.DoesBusiness q.contacts ∧ q.filingRequired18633) ∨
  ∃ r ∈ q.registrations, InForce q.period r

theorem independent_registration (q : Account) : connected q ↔ OwesFromContact q := by
  simp [connected,OwesFromContact,registered,partial_tax_year,EnterpriseLaw.affirmative_contact]
  grind

def operational (q : Account) := {q.contacts with organizedInCA := false}
def finished (llp : Bool) (q : Account) :=
  q.finalReturnForPrecedingYear.any (fun f => MembersLaw.finalTax (taxForm llp) f == some true)

def exempt (llp : Bool) (q : Account) :=
  !(EnterpriseLaw.createReport (operational q)).doingUnder23101 &&
    (q.period.dayCount ≤ 15 || finished llp q || (!llp && q.dissolutionBefore1997.any oldLP))

def Released (llp : Bool) (q : Account) :=
  ¬EnterpriseLaw.DoesBusiness (operational q) ∧
  (civilDay q.period.last < civilDay q.period.first + 15 ∨
   (∃ f, q.finalReturnForPrecedingYear = some f ∧ MembersLaw.lastComplete (taxForm llp) f ∧
     f.precedingFinalDesignatedAndCorrectForm ∧ f.noLaterReturnToReflectThisTaxRequired ∧
     f.submittedFinal.stamp ≤ f.lastAuthorizedFilingDay.stamp ∧ ¬f.didBusinessThereafter ∧
     f.correctCertificateOrNotice ∧ f.filedWithSOS.stamp < (MembersLaw.anniversary f).stamp) ∨
   (¬llp ∧ ∃ h, q.dissolutionBefore1997 = some h ∧ Dissolved h))

theorem no_annual_tax (llp : Bool) (q : Account) : exempt llp q ↔ Released llp q := by
  have dayCount : q.period.dayCount ≤ 15 ↔ civilDay q.period.last < civilDay q.period.first + 15 := by
    unfold Dates.dayCount
    omega
  simp only [exempt,Released,finished,Bool.not_eq_true',Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    any_witness,beq_iff_eq,←EnterpriseLaw.affirmative_contact,dayCount,legacy_release,MembersLaw.wind_up,
    true_iff]
  grind

structure Bill where
  annualDollars : Nat
  statutoryDue : Option Date
  adjustedDue : Option Date
  ftbMustNotifyCancellationRequirement : Bool
  deriving Repr, ToJson, DecidableEq

def charge (llp : Bool) (q : Account) :=
  if connected q && !exempt llp q then
    Bill.mk 800 (some (usualDue q)) (some q.adjustedPaymentDeadline) q.thisReturnDesignatedFinal
  else Bill.mk 0 none none q.thisReturnDesignatedFinal

def Assessment (llp : Bool) (q : Account) (v : Bill) :=
  v.ftbMustNotifyCancellationRequirement = q.thisReturnDesignatedFinal ∧
  ((OwesFromContact q ∧ ¬Released llp q ∧ v.statutoryDue = some (usualDue q) ∧
      v.adjustedDue = some q.adjustedPaymentDeadline ∧ v.annualDollars = 800 ∧
      ∀ r : MembersLaw.NewRegistrant, r.yearBegan = 2025 → MembersLaw.firstPrivilege true r = v.annualDollars) ∨
   ((¬OwesFromContact q ∨ Released llp q) ∧ v.statutoryDue = none ∧ v.adjustedDue = none ∧ v.annualDollars = 0))

theorem full_amount (llp : Bool) (q : Account) (v : Bill) : charge llp q = v ↔ Assessment llp q v := by
  have base := MembersLaw.no_first_year_discount_in_2025 true
  cases v
  simp [charge,Assessment,←independent_registration,←no_annual_tax]
  grind

def gap := "核实 2025 税期、营业因素、SOS 登记与终止、前期最终申报和展延后的缴款截止日"
def annual (llp : Bool) (q : Account) :=
  requireFacts (records llp q) gap (assess (formMatches llp q.firm) (exempt llp q) (charge llp q))

def Terms (llp : Bool) (q : Account) (y : Outcome Bill) :=
  Supported (records llp q) gap (Determination (Constituted llp q.firm) (Released llp q) (Assessment llp q) y) y

theorem levy_and_notice (llp : Bool) (q : Account) (y : Outcome Bill) :
    annual llp q = y ↔ Terms llp q y := by
  apply supported Iff.rfl
  exact determines (partnership_form llp q.firm) (no_annual_tax llp q) (full_amount llp q) y

def opened (llp : Bool) : Account :=
  ⟨⟨⟨2025,12,16⟩,⟨2025,12,31⟩⟩, if llp then .foreignLLP else .lp 2 1 1,
    ⟨false,false,false,true,[]⟩,true,[⟨⟨2025,12,16⟩,none⟩],none,none,false,⟨2026,3,16⟩⟩

def franchise (llp : Bool) := rule (Terms llp) (annual llp) (levy_and_notice llp) (opened llp)

theorem short_period_and_registration :
    let q := opened true
    annual true q = .ordinary ⟨800,some ⟨2026,3,15⟩,some ⟨2026,3,16⟩,false⟩ ∧
    (charge true {q with period := ⟨⟨2025,12,17⟩,⟨2025,12,31⟩⟩}).annualDollars = 0 ∧
    (charge true {q with registrations := []}).annualDollars = 0 ∧
    (charge true {q with registrations := [], contacts := agentSales}).annualDollars = 800 := by
  decide +kernel
end TaxLaw.CheckCorporate.PartnershipDates
