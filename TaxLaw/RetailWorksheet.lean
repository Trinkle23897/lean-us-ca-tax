import TaxLaw.UseCollection
import TaxLaw.Households
namespace TaxLaw.PurchaseTax
open Lean
open California Retail

structure OtherPayment where
  paidOn : Date
  priorToUseSameDay : Bool
  salesUseOrReimbursementOnSamePropertyByStateLocalOrDC : Bool
  cents : Nat
  deriving Repr, FromJson, ToJson

def allowedBefore (usedHere : Date) (p : OtherPayment) :=
  p.salesUseOrReimbursementOnSamePropertyByStateLocalOrDC &&
    (p.paidOn.stamp < usedHere.stamp || (p.paidOn.stamp == usedHere.stamp && p.priorToUseSameDay))

theorem nothing_later (d : Date) (p : OtherPayment) :
    allowedBefore d p ↔ p.salesUseOrReimbursementOnSamePropertyByStateLocalOrDC ∧
      (p.paidOn.stamp < d.stamp ∨ (p.paidOn.stamp = d.stamp ∧ p.priorToUseSameDay)) := by
  simp [allowedBefore]

structure Purchase where
  key : Nat
  transactionAtFirstUse : Transaction2025
  usedInTrade : Bool
  otherPayment : Option OtherPayment
  deriving Repr, FromJson, ToJson

def permittedPayment (p : Purchase) := match p.otherPayment with
  | none => 0
  | some v => if allowedBefore p.transactionAtFirstUse.date v then v.cents else 0

def preparedSale (p : Purchase) :=
  { p.transactionAtFirstUse with paidToOtherState := permittedPayment p }

def ordinary (p : Purchase) :=
  let t := p.transactionAtFirstUse
  (match t.goods with | .ordinary => true | _ => false) &&
    t.site == .purchasedOutsideUsedHere && t.paidToOtherState == 0 &&
    t.dischargedUseCents == 0 && !p.otherPayment.any (fun a => !a.paidOn.valid)

def retailRow (p : Purchase) : Except String Row :=
  if ordinary p then (Retail.calculate (preparedSale p)).map (fun d => ⟨d.tax,p.usedInTrade⟩)
  else .error "Supply ordinary items for California use without payments to California or an authorized collector. Supply other-state tax exactly once."

theorem use_row (p : Purchase) (r : Row) (done : retailRow p = .ok r) :
    ordinary p ∧ ∃ d, Retail.calculate (preparedSale p) = .ok d ∧
      d.tax = r.tax ∧ r.business = p.usedInTrade := by
  unfold retailRow at done
  split at done
  · cases h : Retail.calculate (preparedSale p) <;> simp [Except.map,h] at done
    cases done
    exact ⟨by assumption,_,rfl,rfl,rfl⟩
  · contradiction

structure Purchases where
  taxpayer : Personal.Input
  items : List Purchase
  estimateForSmallPersonalItems : Bool
  electHalfOnSeparateReturn : Bool
  eligibleOriginal540NoPermitFullListAndPaymentsVerified : Bool
  deriving Repr, ToJson, FromJson

structure Filed where
  income : Personal.Output
  sheet : Line91
  reported : Nat
  unboundRemainder : Nat
  line : Returns.UseLine
  netTaxPlusReportedUse : Int
  settlement : Returns.Applied
  deriving Repr, ToJson

def settle (t : Personal.Output) (l : SALT.Ledger) (s : Line91) (half : Bool) : Filed :=
  let paid := l.caWithholding+((SALT.estimates l).map (·.amount)).sum
  let c := t.california
  let reported := if half then s.due/2 else s.due
  let applicable := paid+(c.totalTax-c.netTax).toNat
  ⟨t,s,reported,s.due-reported,Returns.line91 reported false,t.netTax+reported,
    Returns.applyFirst applicable reported c.totalTax.toNat⟩

-- Line 91 is a liability. It is not evidence of a 2025 deductible
-- payment and never changes either the 1040 or the 540 income base.
theorem separate_account (t : Personal.Output) (l : SALT.Ledger) (s : Line91) (h : Bool) :
    let r := settle t l s h
    r.income = t ∧ r.reported + r.unboundRemainder = s.due ∧
    r.settlement.toUse+r.settlement.useDue = r.reported ∧
    (r.settlement.useDue > 0 → r.settlement.toIncome = 0) ∧
    r.netTaxPlusReportedUse = t.netTax+r.reported := by
  simp [settle,Returns.applyFirst]; split <;> omega

def validRequest (x : Purchases) :=
  x.eligibleOriginal540NoPermitFullListAndPaymentsVerified &&
    (!x.electHalfOnSeparateReturn || x.taxpayer.base.household.filing == .mfs) &&
    decide ((x.items.map Purchase.key).Nodup)

def file (x : Purchases) : Except String Filed :=
  if !validRequest x then .error "Review election, separate filing status, unique items and registration"
  else match x.taxpayer.localTaxes?,Personal.calculate x.taxpayer,x.items.mapM retailRow with
    | none,_,_ => .error "Supply a complete personal tax ledger with dates of actual payments"
    | _,.error e,_ | _,_,.error e => .error e
    | some l,.ok c,.ok xs =>
      match compute91 c.california.worldAGI x.estimateForSmallPersonalItems xs with
      | .error e => .error e
      | .ok s =>
        if x.electHalfOnSeparateReturn && s.due%2 != 0 then
          .error "Confirm whole-dollar treatment of the split election"
        else .ok (settle c l s x.electHalfOnSeparateReturn)

theorem both_and_91 (x : Purchases) (r : Filed) (ok : file x = .ok r) :
    Personal.calculate x.taxpayer = .ok r.income ∧
      r.netTaxPlusReportedUse = r.income.netTax+r.reported ∧
      (x.electHalfOnSeparateReturn → r.reported = r.unboundRemainder) ∧
      ∃ rows, x.items.mapM retailRow = .ok rows ∧
        compute91 r.income.california.worldAGI x.estimateForSmallPersonalItems rows = .ok r.sheet := by
  unfold file at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp only [settle]
  grind
end TaxLaw.PurchaseTax
