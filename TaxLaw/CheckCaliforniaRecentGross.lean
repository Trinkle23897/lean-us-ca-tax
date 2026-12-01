import TaxLaw.CheckCaliforniaService
import TaxLaw.ThreeStateEvents
import TaxLaw.UniformedPay

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)

structure Pension where
  yearBegan : Nat
  filing : TaxCode.Individual.Filing
  federalAGIDollars : Int
  kind : Uniform.Source
  otherwiseIncludedDollars : Nat
  deriving Repr, ToJson, FromJson

def pensionRun (survivor : Bool) (x : Pension) : Outcome Nat :=
  let p : Uniform.Claimed :=
    ⟨x.yearBegan,x.filing,x.federalAGIDollars,x.kind,x.otherwiseIncludedDollars⟩
  ordinaryWhen (Uniform.active survivor p && !Uniform.over p) (Uniform.capped p)

def paymentKind (s : Bool) : Uniform.Source → Prop
  | .survivor dod named => s ∧ named ∧ dod
  | .uniform service fed => ¬s ∧ fed ∧
      (service = .armedForces ∨ service = .publicHealthCommissioned ∨
       service = .noaaCommissioned ∨ service = .federalGuard true)

theorem pay_agrees (s : Bool) (a : Uniform.Source) :
    Uniform.eligible s a ↔ paymentKind s a := by
  cases a with
  | survivor => simp [Uniform.eligible,paymentKind]; grind
  | uniform service _ => cases service <;> simp [Uniform.eligible,Uniform.uniformed,paymentKind] <;> grind

def pensionLaw (s : Bool) (x : Pension) :=
  effectLaw (2025 ≤ x.yearBegan ∧ x.yearBegan ≤ 2029 ∧ paymentKind s x.kind ∧
    (x.federalAGIDollars ≤ 125000 ∨
      (x.federalAGIDollars ≤ 250000 ∧ (x.filing = .mfj ∨ x.filing = .qss))))
    (fun n => n ≤ x.otherwiseIncludedDollars ∧ n ≤ 20000 ∧ (n = 20000 ∨ n = x.otherwiseIncludedDollars))

theorem pension_agrees (s : Bool) (x : Pension) (y : Outcome Nat) :
    pensionRun s x = y ↔ pensionLaw s x y := by
  apply effect_agrees
  · simp [Uniform.active,Uniform.over,Uniform.threshold,pay_agrees]; grind
  · intro n; simp only [Uniform.capped]; omega

def military (survivor : Bool) : Rule :=
  rule (pensionLaw survivor) (pensionRun survivor) (pension_agrees survivor)
    ⟨2025,.mfj,250000,if survivor then .survivor true true else .uniform (.federalGuard true) true,23000⟩

structure EventReceipt where
  corporate : Bool
  firstDay : Date
  lastDay : Date
  payment : ProtectedLaw.CanyonFacts
  deriving Repr, ToJson, FromJson

def eventDates (x : EventReceipt) : Bool :=
  x.firstDay.valid && x.lastDay.valid && x.payment.received.valid &&
    x.firstDay.year == x.payment.year &&
    x.firstDay.stamp ≤ x.payment.received.stamp && x.payment.received.stamp ≤ x.lastDay.stamp

abbrev Compensation := Nat × Option ProtectedLaw.Duty × Nat

def receiptProblem := "Match the receipt to the first and last days of the tax year."

def canyonRun (corporate : Bool) (x : EventReceipt) : Outcome Compensation :=
  if x.corporate != corporate then .outside
  else if !eventDates x then .needs receiptProblem
  else match ProtectedLaw.countyEvent x.payment with
    | none => .outside
    | some c => .ordinary c

def compensable (p : ProtectedLaw.CanyonFacts) : Prop :=
  p.source ≠ .other ∧ p.from20220501ElevatedTemperatureEvent ∧ p.reason ≠ .other ∧
    2024 ≤ p.year ∧ p.year < 2029 ∧ 20240301 ≤ p.received.stamp

def canyonLaw (corporate : Bool) (x : EventReceipt) : Outcome Compensation → Prop
  | .outside => corporate ≠ x.corporate ∨ (eventDates x ∧ ¬compensable x.payment)
  | .needs m => corporate = x.corporate ∧ ¬eventDates x ∧ m = receiptProblem
  | .ordinary v => corporate = x.corporate ∧ eventDates x ∧ compensable x.payment ∧
    v.1 = x.payment.amount ∧ v.2.2 = 20291201 ∧
    v.2.1 = (if x.payment.ftbRequest then some .ftbPrescribedPaymentDocumentation else none)
  | .special _ => False

theorem canyon_agrees (b : Bool) (x : EventReceipt) (y : Outcome Compensation) :
    canyonRun b x = y ↔ canyonLaw b x y := by
  by_cases h : x.corporate = b
  · by_cases d : eventDates x
    · have ok : x.payment.received.valid := by simp [eventDates] at d; grind
      have legal (v : Compensation) := ProtectedLaw.year_day_and_repeal x.payment v
      have any := legal (x.payment.amount,
        if x.payment.ftbRequest then some .ftbPrescribedPaymentDocumentation else none,20291201)
      cases e : ProtectedLaw.countyEvent x.payment <;> cases y <;>
        simp [canyonRun,canyonLaw,h,d,e,compensable] <;> grind
    · cases y <;> simp [canyonRun,canyonLaw,h,d]; grind
  · cases y <;> simp [canyonRun,canyonLaw,h,Ne.symm h]

def canyon (corporate : Bool) : Rule :=
  let x := ProtectedLaw.eventFromInsurer ⟨2025,5,28⟩
  rule (canyonLaw corporate) (canyonRun corporate) (canyon_agrees corporate)
    ⟨corporate,⟨2025,1,1⟩,⟨2025,12,31⟩,{x with year := 2025}⟩

theorem fiscal_year_receipt :
    canyonRun true ⟨true,⟨2025,7,1⟩,⟨2026,6,30⟩,
      {ProtectedLaw.eventFromInsurer ⟨2026,3,15⟩ with year := 2025}⟩ =
      .ordinary (6000,some .ftbPrescribedPaymentDocumentation,20291201) := by decide +kernel

end TaxLaw.CheckCalifornia.Recent
