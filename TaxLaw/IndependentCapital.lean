import TaxLaw.CheckFederalCapital

namespace TaxLaw.IndependentCapital
open CheckFederalCapital StatutoryCheck

/-- Amounts are cents. Filing status, character and recognition are tax facts.
    Special holding periods and deemed transactions use the signed term entries. -/
def annualAllowance : Recipient → Nat
  | .individual .mfs => 150000
  | .corporation _ => 0
  | _ => 300000

/-- §1211. Offset capital gains first. Limit the excess separately. -/
def losses (w : Recipient) (g l : Nat) : Nat × Nat :=
  let d := min (l - g) (annualAllowance w)
  (min g l + d, d)

theorem allowed1211 (w : Recipient) (a : Totals) :
    ((net w a).allowedLoss1211, (net w a).againstOtherIncome) =
    losses w (a.shortGains + a.longGains) (a.shortLosses + a.longLosses) := by
  have hw : w.cap = annualAllowance w := by
    cases w with
    | individual s => cases s <;> rfl
    | corporation _ | estateOrTrust | otherNoncorporate => rfl
  simp only [net, ceiling, losses, hw, Prod.mk.injEq]
  omega

/-- §§1222(1)–(4). The sale at the anniversary is short-term.
    A separate statutory entry already includes any special holding period. -/
def longTerm : Entry → Bool
  | .dated acquired sold .. => decide (sold.stamp > acquired.stamp + 10000)
  | .longEntry _ => true
  | _ => false

def recognized : Entry → Int
  | .dated _ _ price basis adjustment => (price : Int) + adjustment - basis
  | .shortEntry n | .longEntry n => n
  | .noncapital => 0

theorem transaction1222 (e : Entry) (h : e.valid = true) :
    e.long = longTerm e ∧ e.amount = recognized e := by
  cases e with
  | dated b d p c a =>
    simp only [Entry.valid, Bool.and_eq_true] at h
    have valid := h.1.1
    simp only [California.Date.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    have anniversary : (ISO.afterMonths b 12).stamp = b.stamp + 10000 := by
      simp only [ISO.afterMonths, California.Date.stamp]
      omega
    simp only [Entry.long, Markets.laterYear, longTerm, anniversary, Entry.amount, recognized, true_and]
    omega
  | shortEntry _ | longEntry _ | noncapital => exact ⟨rfl, rfl⟩

def grossAmounts (es : List Entry) (prior : Nat) : Totals :=
  let column := fun (long gain : Bool) => (es.map fun e =>
    if longTerm e == long then (if gain then recognized e else -recognized e).toNat else 0).sum
  ⟨column false true, column false false + prior, column true true, column true false⟩

theorem gross1222 (es : List Entry) (prior : Nat) (h : es.all Entry.valid = true) :
    es.foldr post {shortLosses := prior} = grossAmounts es prior := by
  induction es with
  | nil => simp [grossAmounts]
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨term, amount⟩ := transaction1222 e h.1
    rw [List.foldr_cons, ih h.2]
    cases ht : longTerm e <;> simp [post, term, amount, grossAmounts, ht, Nat.add_assoc]

/-- §1222(5)–(11). Remove only §1212(a)(1) amounts for paragraph (10).
    Subtract the full loss allowance, including amounts offsetting gains. -/
def annualReport (who : Recipient) (a : Totals) : Annual :=
  let g := a.shortGains + a.longGains
  let l := a.shortLosses + a.longLosses
  let allowed := losses who g l
  let shortLoss := a.shortLosses - a.shortGains
  let longGain := a.longGains - a.longLosses
  ⟨a, allowed.1, allowed.2, a.shortGains - a.shortLosses, shortLoss,
   longGain, a.longLosses - a.longGains, g - l, l - who.carry - allowed.1, longGain - shortLoss⟩

theorem amounts1222 (who : Recipient) (a : Totals) :
    net who a = annualReport who a := by
  simp only [annualReport, ← allowed1211 who a]
  simp only [net, ceiling, Annual.mk.injEq, true_and]
  omega

def predict (x : Books) : Outcome Annual :=
  if x.entries.all Entry.valid then
    let a := annualReport x.recipient (grossAmounts x.entries x.recipient.carry)
    match x.recipient with
    | .individual .mfs => .special a
    | _ => .ordinary a
  else .needs datesNeeded

theorem all_books (x : Books) : capital.run x = predict x := by
  change run x = predict x
  by_cases h : x.entries.all Entry.valid = true
  · have ha : book x = grossAmounts x.entries x.recipient.carry := gross1222 _ _ h
    simp only [run, predict, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha, amounts1222]
    cases x.recipient with
    | individual s => cases s <;> rfl
    | corporation _ | estateOrTrust | otherNoncorporate => rfl
  · simp [run, predict, h]

/-- The old §1.1211-1(b)(2) formula for a single filer with only a long loss
    and ample taxable income. P.L. 99-514 replaced §1211(b) after 1986. -/
theorem long_loss_after_1986 :
    let x : Books := ⟨.individual .single,[.longEntry (-200000)]⟩
    (net x.recipient (book x)).againstOtherIncome = 200000 ∧
    min 300000 (200000 / 2 : Nat) = 100000 := by decide +kernel

theorem only_paragraph_a1_is_removed :
    let es : List Entry := [.longEntry 20000,.shortEntry (-10000)]
    let c : Books := ⟨.corporation 50000,es⟩
    let r : Books := ⟨.corporation 0,.shortEntry (-50000) :: es⟩
    book c = book r ∧ (net c.recipient (book c)).netCapitalLoss = 0 ∧
    (net r.recipient (book r)).netCapitalLoss = 40000 := by decide +kernel

theorem calendar_anniversary :
    let e := fun d => Entry.dated ⟨2024,2,27⟩ ⟨2025,2,d⟩ 100 0 0
    (e 27).valid ∧ (e 28).valid ∧ !(e 27).long ∧ (e 28).long := by decide +kernel

end TaxLaw.IndependentCapital
