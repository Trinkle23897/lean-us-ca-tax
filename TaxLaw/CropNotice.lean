import TaxLaw.CropCredit
namespace TaxLaw.Growers
open Lean
open California

inductive Payee where
  | nonCorporate | ordinaryCorporation | specifiedOrdinary | specified521
  deriving DecidableEq, FromJson, ToJson, Repr

def eligible (y : Payee) := y != .ordinaryCorporation
def useHere (y : Payee) (payeeNonpatronage : Bool) :=
  eligible y && !(y == .specifiedOrdinary && payeeNonpatronage)

-- §1.199A-8(d)(8). An amount passing *to* another specified
-- cooperative must not generate a second §199A(g)(1) deduction.
def feedNext (y : Payee) (qualifiedPayment value : Nat) :=
  if y == .specifiedOrdinary || y == .specified521 then value-qualifiedPayment else value

theorem other_cooperative (n : Nat) :
    eligible .specifiedOrdinary ∧ !useHere .specifiedOrdinary true ∧ useHere .specified521 true ∧
    feedNext .specifiedOrdinary n n = 0 ∧ feedNext .specified521 n n = 0 ∧
    !eligible .ordinaryCorporation := by simp [eligible,useHere,feedNext]

inductive Payment where
  | dividend (p : Patron.Payment)
  | perUnit (marketedByAgreementIndependentOfEarnings : Bool) (cash certificate : Nat)
      (statedAndEffective1388hConsent : Bool)
  | other
  deriving FromJson, ToJson, Repr

-- Regulations include advances on patronage and per-unit money.
def described : Payment → Nat
  | .dividend p => if Patron.patronage p then Patron.allocatable p else 0
  | .perUnit agreement cash cert consent =>
      if agreement then cash+(if consent then cert else 0) else 0
  | .other => 0

theorem agreement (cash face : Nat) (b : Bool) :
    described (.perUnit false cash face b) = 0 ∧
    described (.perUnit true cash face false) = cash ∧
    described (.perUnit true cash face true) = cash+face := by simp [described]

-- Calendar-year cooperatives only. The arithmetic can also replay
-- historical regulatory examples. The return adapter admits only 2025.
def within (year : Nat) (posted : Date) :=
  posted.valid && year*10000+101 ≤ posted.stamp && posted.stamp ≤ (year+1)*10000+915

theorem ninth_month (d : Date) :
    within 2025 d = (d.valid && 20250101 ≤ d.stamp && d.stamp ≤ 20260915) ∧
    within 2025 ⟨2026,9,15⟩ ∧ !within 2025 ⟨2026,9,16⟩ := ⟨rfl,by decide,by decide⟩

structure Notice where
  yearCoop : Nat
  kind : Payment
  payee : Payee
  payeeNonpatronage : Bool
  paymentReceived : Date
  mail : Date
  noticeReceived : Date
  due1099PATR : Date
  qualifiedPortionOfPayment : Nat
  deductionAttributable : Nat
  writtenAllocation : Nat
  awardAndQualifiedAmountsOnFormOrAttachment : Bool
  deriving Repr, FromJson, ToJson

def calendar (t : Notice) :=
  t.paymentReceived.valid && t.mail.valid && t.noticeReceived.valid && t.due1099PATR.valid &&
  t.mail.stamp ≤ t.noticeReceived.stamp &&
  (match t.kind with | .dividend p => within t.yearCoop p.payment && p.payment.stamp ≤ t.paymentReceived.stamp
                      | _ => within t.yearCoop t.paymentReceived)

-- No inference of the QPAI to which a payment is attributable.
-- Establish this split independently, even if the cooperative retains
-- the entire deduction. §199A(b)(7) can STILL apply.
def qualifying (v : Exchange) (t : Notice) :=
  if v.source.patronage && specified v.cooperative && eligible t.payee &&
      allowable v.cooperative v.unrelatedBusiness511 v.source > 0 &&
      t.awardAndQualifiedAmountsOnFormOrAttachment then
    min t.qualifiedPortionOfPayment (described t.kind) else 0

def designated (v : Exchange) (t : Notice) :=
  if qualifying v t > 0 && useHere t.payee t.payeeNonpatronage && within t.yearCoop t.mail &&
      t.noticeReceived.stamp ≤ t.due1099PATR.stamp then
    min t.writtenAllocation (min t.deductionAttributable (v.timelyAwardSum/100)) else 0

theorem timely_written (v : Exchange) (t : Notice) :
    designated v t * 100 ≤ v.timelyAwardSum ∧
    designated v t ≤ t.deductionAttributable ∧
    (0 < designated v t → within t.yearCoop t.mail ∧
      t.noticeReceived.stamp ≤ t.due1099PATR.stamp ∧ useHere t.payee t.payeeNonpatronage ∧
      0 < qualifying v t) ∧
    qualifying v {t with writtenAllocation := 0} = qualifying v t := by
  refine ⟨?_,?_,?_,rfl⟩ <;> simp [designated] <;> grind

-- §199A(g)(2)(A) specifies receipt of the payment. The final
-- regulation §1.199A-8(d)(4) specifies receipt of the notice.
-- Do not pick a year when the two dates land in different returns.
def commonYear (t : Notice) :=
  if t.paymentReceived.year == t.noticeReceived.year then some t.paymentReceived.year else none

theorem timing_conflict (t : Notice) :
    commonYear t = none ↔ t.paymentReceived.year ≠ t.noticeReceived.year := by
  simp [commonYear]
end TaxLaw.Growers
