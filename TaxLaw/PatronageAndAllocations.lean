import TaxLaw.ProducerAndMemberIncome
namespace TaxLaw.CompanyGroupLaw
open Lean
open Patron (Payment RecipientEffect)
deriving instance Repr,ToJson,FromJson for Patron.Alternative,Patron.Receipt
deriving instance Repr,ToJson,DecidableEq for RecipientEffect

/-- A genuine written notice. Qualified checks and the timing and
    duration of consents are resolved under §1388(c)(2)–(4). -/
def paidInTime (p : Payment) :=
    p.payment.valid ∧ 20250101≤p.payment.stamp ∧ p.payment.stamp≤20260915
    deriving Decidable

def enoughCashWithConsent (p : Payment) :=
    p.writtenNoticeFace+p.otherPropertyAtFairValue ≤ 4*p.cash ∧
     (p.validConsent ∨ (p.redeemableAtFaceAndWrittenRightGiven ∧ 90≤p.redeemableThroughDayAfterPayment))
    deriving Decidable

theorem cash_and_notice (x : Payment) : Patron.qualified x ↔ enoughCashWithConsent x := by
   simp [Patron.qualified,Patron.total,enoughCashWithConsent];omega

def currentPatronage (x : Payment) : Option (Bool × Nat) :=
   if !x.payment.valid || !Patron.patronage x then none
   else some (Patron.qualified x,Patron.coopDeduct x)

theorem money_and_qualified_paper (x : Payment) (v : Bool × Nat) :
   currentPatronage x=some v ↔ x.payment.valid ∧ x.volumeOrValue ∧
   x.legalPreexistingObligation ∧ x.earningsFromPatronsWithRatableTreatment ∧
   (v.1 ↔ enoughCashWithConsent x) ∧ v.2=(if paidInTime x then
     x.cash+x.otherPropertyAtFairValue+(if v.1 then x.writtenNoticeFace else 0) else 0) := by
   have qual := cash_and_notice x
   have dates : Patron.timely x ↔ paidInTime x := by simp [Patron.timely,paidInTime,and_assoc]
   rcases v with ⟨v,w⟩
   cases h : Patron.qualified x <;>
    simp [currentPatronage,Patron.patronage,Patron.coopDeduct,Patron.allocatable,Patron.total,h,dates] <;> grind

def canPriceNotice : Patron.Receipt → Bool
   | .patronage x _ => Patron.patronage x
   | _ => true

def patronReceipt (t : Patron.Receipt) : Option RecipientEffect :=
   if canPriceNotice t then some (Patron.treat t) else none

def observedReceipt : Patron.Receipt → RecipientEffect
   | .patronage x t =>
      let v := x.cash+x.otherPropertyAtFairValue+(if enoughCashWithConsent x then x.writtenNoticeFace else 0)
      .reportedAndReducesBasis (Patron.patron t v)
   | .nonqualifiedCertificateIssued => .certificateBasis 0
   | .certificateFromEstate b => .certificateBasis b
   | .businessDisposition basis face amount =>
      let o := min face amount-basis
      .ordinaryAndReviewExcess o ((amount:Int)-basis-o)

theorem customer_receives (r : Patron.Receipt) (v : RecipientEffect) :
   patronReceipt r=some v ↔ canPriceNotice r ∧ v=observedReceipt r := by
   have e : Patron.treat r=observedReceipt r := by
     cases r
     case patronage x t =>
       simp [observedReceipt,Patron.treat,Patron.allocatable,Patron.total,cash_and_notice];split <;> simp
     case businessDisposition b f n =>
       have eq : min (n-b) (f-b)=min f n-b := by omega
       simp [observedReceipt,Patron.treat,eq]
     all_goals rfl
   simp [patronReceipt,e];grind

/-- Third component records a strict preference for recomputing
    prior years, which precludes another current deduction.
    Decrease recomputed on the *deductible redemption payment*
    under §1383(b)(2). A tie leaves the method open. -/
def cooperativeTax (t : Patron.Alternative) :=
    if t.nonqualifiedRedemptionDeductible then some (Patron.settle t) else none

theorem refund_on_prior_decrease (t : Patron.Alternative) (v : Option (Nat × Nat × Bool)) :
    some (cooperativeTax t)=some v ↔
     (v=none ∧ ¬t.nonqualifiedRedemptionDeductible) ∨
     (t.nonqualifiedRedemptionDeductible ∧
       v=some (min t.taxWithCurrentDeduction (t.taxWithout-t.computedDecreasesInPriorTax),
               t.computedDecreasesInPriorTax-t.taxWithout,
               decide (t.taxWithout<t.taxWithCurrentDeduction+t.computedDecreasesInPriorTax))) := by
    have eq : Patron.settle t=(min t.taxWithCurrentDeduction (t.taxWithout-t.computedDecreasesInPriorTax),
               t.computedDecreasesInPriorTax-t.taxWithout,
               decide (t.taxWithout<t.taxWithCurrentDeduction+t.computedDecreasesInPriorTax)) := by
      simp [Patron.settle,Prod.mk.injEq];omega
    simp [cooperativeTax,eq];grind
end TaxLaw.CompanyGroupLaw
