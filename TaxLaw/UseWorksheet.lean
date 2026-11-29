import TaxLaw.RetailChecks
namespace TaxLaw.PurchaseTax
open Lean
open California.Sales

/-! 2025 Form 540, line 91. One worksheet for items at one rate.
    The per-item cent receipts remain evidence for the §6406 cap.
    Enter purchases in whole dollars before multiplying on line 3. -/
structure Row where
  tax : California.Sales.Receipt
  business : Bool

def table (request : Bool) (row : Row) : Bool :=
  request && !row.business && row.tax.baseCents < 100000

def measured (estimate : Bool) (rows : List Row) := rows.filter fun r => !table estimate r
def estimated (estimate : Bool) (rows : List Row) := rows.filter (table estimate)
def cost (rows : List Row) := (rows.map fun x => x.tax.baseCents).sum
def unpaid (rows : List Row) := (rows.map fun x => x.tax.netCents).sum
def credit (rows : List Row) := (rows.map fun x => min x.tax.creditCents x.tax.grossCents).sum
def whole (cents : Nat) := (cents+50)/100

structure Line91 where
  actualNetCents : Nat
  tableCoveredCents : Nat
  taxablePurchases : Nat
  ratePPM : Nat
  measuredDollars : Nat
  fromTable : Nat
  beforeCredit : Nat
  otherStateCredit : Nat
  due : Nat
  deriving Repr, DecidableEq, ToJson

def rateOf (xs : List Row) := ((xs.head?).map fun p => p.tax.ratePPM).getD 0

def worksheet (agi : Int) (estimate : Bool) (rows : List Row) : Line91 :=
  let actual := measured estimate rows
  let estimatedTax := unpaid (estimated estimate rows)
  let price := whole (cost actual)
  let rate := rateOf actual
  let grossDollars := (price*rate+500000)/1000000
  let lookup := if estimatedTax = 0 then 0 else personalLookup agi
  let allowed := min grossDollars (whole (credit actual))
  ⟨unpaid rows,estimatedTax,price,rate,grossDollars,lookup,grossDollars+lookup,
    allowed,grossDollars+lookup-allowed⟩

def oneRate (estimate : Bool) (rows : List Row) :=
  let items := measured estimate rows
  items.all fun r => r.tax.ratePPM == rateOf items

def compute91 (agi : Int) (estimate : Bool) (rows : List Row) : Except String Line91 :=
  if cost rows > 1000000 then .error "Review mandatory CDTFA registration above $10,000 under §6225"
  else if rows.any (fun r => r.tax.partialBaseCents != 0) || !oneRate estimate rows then
    .error "Multiple rates or partial exemption require separate worksheets"
  else
    let w := worksheet agi estimate rows
    if w.due == 0 && w.actualNetCents > 0 then .error "Review rounding and zero-box selection"
    else .ok w

theorem by_item (b : Bool) (rows : List Row) (x : Row) :
    x ∈ estimated b rows ↔ x ∈ rows ∧ b ∧ ¬x.business ∧ x.tax.baseCents < 100000 := by
  simp [estimated,table,and_assoc]

theorem exactly_once (b : Bool) (xs : List Row) :
    unpaid (measured b xs) + unpaid (estimated b xs) = unpaid xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : table b x <;> simp [measured,estimated,unpaid,h] at * <;> omega

theorem capped_here (agi : Int) (b : Bool) (xs : List Row) :
    let w := worksheet agi b xs
    w.otherStateCredit ≤ w.measuredDollars ∧
    w.fromTable ≤ w.due ∧ w.due+w.otherStateCredit = w.beforeCredit ∧
    w.fromTable = if unpaid (estimated b xs) = 0 then 0 else personalLookup agi := by
  simp [worksheet]; omega

theorem use_worksheet (agi : Int) (b : Bool) (xs : List Row) (w : Line91)
    (ok : compute91 agi b xs = .ok w) :
    cost xs ≤ 1000000 ∧
    (∀ x ∈ measured b xs, x.tax.ratePPM = w.ratePPM) ∧
    w.taxablePurchases = (cost (measured b xs)+50)/100 ∧
    w.measuredDollars = (w.taxablePurchases*w.ratePPM+500000)/1000000 ∧
    w.due = w.measuredDollars + w.fromTable - w.otherStateCredit := by
  unfold compute91 at ok
  simp at ok
  grind [oneRate,worksheet,whole]
end TaxLaw.PurchaseTax
