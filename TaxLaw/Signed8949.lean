import TaxLaw.IndependentCapital

namespace TaxLaw.Signed8949
open Lean StatutoryCheck CheckFederalCapital
open California (Date)

/-- The second case is the nondealer grantor's cash closing of a covered
    standalone stock option under §1234(b) and 26 CFR 1.6045-1(m).
    It presumes no overriding straddle, mark-to-market or §1256 rule. -/
inductive Period where
  | ordinary
  | closedWrittenStockOption
  deriving DecidableEq, Repr, ToJson, FromJson

structure Row where
  period : Period
  opened : Date
  disposed : Date
  proceedsCents : Int
  basisCents : Nat
  adjustmentCents : Int
  deriving Repr, ToJson, FromJson

def Row.datesOK (r : Row) := (Entry.dated r.opened r.disposed 0 0 0).valid

def Row.optionOK (r : Row) :=
  r.period == .ordinary || (r.opened.year ≥ 2014 && r.basisCents == 0)

def Row.entry (r : Row) : Entry :=
  let h := r.proceedsCents - r.basisCents + r.adjustmentCents
  match r.period with
  | .closedWrittenStockOption => .shortEntry h
  | .ordinary =>
    match r.proceedsCents with
    | .ofNat n => .dated r.opened r.disposed n r.basisCents r.adjustmentCents
    | .negSucc _ => if Markets.laterYear r.opened r.disposed then .longEntry h else .shortEntry h

def Row.accountsFor (r : Row) (e : Entry) : Prop :=
  e.amount + r.basisCents = r.proceedsCents + r.adjustmentCents ∧
    (e.long = true ↔ r.period = .ordinary ∧ Markets.laterYear r.opened r.disposed = true)

theorem columns_balance (r : Row) : r.accountsFor r.entry := by
  rcases r with ⟨k,b,d,n,e,g⟩
  cases k <;> cases n <;> cases h : Markets.laterYear b d <;>
    simp [Row.accountsFor, Row.entry, Entry.long, Entry.amount, h] <;> omega

structure Sales where
  recipient : Recipient
  rows : List Row
  entries : List Entry
  deriving Repr, ToJson, FromJson

def Sales.books (x : Sales) : Books := ⟨x.recipient, x.rows.map Row.entry ++ x.entries⟩

def optionNeeded := "Check coverage of the option written since 2014 and zero broker-reported basis"

def run (x : Sales) : Outcome Annual :=
  if !x.rows.all Row.datesOK then .needs datesNeeded
  else if !x.rows.all Row.optionOK then .needs optionNeeded
  else CheckFederalCapital.run x.books

def law (x : Sales) (y : Outcome Annual) : Prop :=
  let dated := ∀ r ∈ x.rows, r.datesOK = true
  let covered := ∀ r ∈ x.rows, r.period = .closedWrittenStockOption →
    2014 ≤ r.opened.year ∧ r.basisCents = 0
  (¬dated ∧ y = .needs datesNeeded) ∨
  (dated ∧ ¬covered ∧ y = .needs optionNeeded) ∨
  (dated ∧ covered ∧ (∀ r ∈ x.rows, r.accountsFor r.entry) ∧ CheckFederalCapital.law x.books y)

theorem agrees (x : Sales) (y : Outcome Annual) : run x = y ↔ law x y := by
  have opt (r : Row) : r.optionOK = true ↔ (r.period = .closedWrittenStockOption →
      2014 ≤ r.opened.year ∧ r.basisCents = 0) := by
    cases k : r.period <;> simp [Row.optionOK, k]
  simp only [run, law, ← opt, ← List.all_eq_true, ← CheckFederalCapital.agrees, columns_balance]
  cases x.rows.all Row.datesOK <;> cases x.rows.all Row.optionOK <;> simp [eq_comm]

/-- Cash premium less all amounts paid on the option is 1099-B box 1d.
    The purchase to close is already included. -/
def written (opened closed : Date) (premium paid : Nat) : Row :=
  ⟨.closedWrittenStockOption, opened, closed, (premium : Int) - paid, 0, 0⟩

def exampleSale : Sales :=
  ⟨.individual .single, [written ⟨2025,1,15⟩ ⟨2025,12,16⟩ 10000 11000], []⟩

def capital : Rule := rule law run agrees exampleSale

/-- Reconcile the signed columns with the independently checked annual
    capital-loss calculation after the transaction-level checks. -/
def predict (x : Sales) : Outcome Annual :=
  if !x.rows.all Row.datesOK then .needs datesNeeded
  else if !x.rows.all Row.optionOK then .needs optionNeeded
  else IndependentCapital.predict x.books

theorem annual_agrees (x : Sales) : capital.run x = predict x := by
  have h : CheckFederalCapital.run x.books = IndependentCapital.predict x.books :=
    IndependentCapital.all_books x.books
  change run x = predict x
  simp only [run, predict, h]

theorem only_legacy_entries (x : Books) :
    capital.run ⟨x.recipient, [], x.entries⟩ = CheckFederalCapital.capital.run x := by rfl

theorem nonnegative_matches (who : Recipient) (b d : Date) (p e : Nat) (g : Int) (es : List Entry) :
    capital.run ⟨who, [⟨.ordinary,b,d,p,e,g⟩], es⟩ =
    CheckFederalCapital.capital.run ⟨who, .dated b d p e g :: es⟩ := by
  change run ⟨who, [⟨.ordinary,b,d,p,e,g⟩], es⟩ = CheckFederalCapital.run ⟨who, .dated b d p e g :: es⟩
  simp [run, CheckFederalCapital.run, Sales.books, Row.entry, Row.optionOK, Row.datesOK, Entry.valid]
  grind

theorem writer_net (opened closed : Date) (premium paid : Nat) :
    (written opened closed premium paid).entry = .shortEntry ((premium : Int) - paid) := by
  simp [written, Row.entry]

theorem broker_example :
    run exampleSale = .ordinary ⟨⟨0,1000,0,0⟩,1000,1000,0,1000,0,0,0,0,0⟩ ∧
    run {exampleSale with rows := [written ⟨2024,1,15⟩ ⟨2025,12,16⟩ 10000 11000]} = run exampleSale := by
  decide +kernel

theorem writer_checks :
    let r := written ⟨2025,1,15⟩ ⟨2025,12,16⟩ 10000 11000
    run {exampleSale with rows := [{r with opened := ⟨2013,12,31⟩}]} = .needs optionNeeded ∧
    run {exampleSale with rows := [{r with basisCents := 11000}]} = .needs optionNeeded ∧
    run {exampleSale with rows := [{r with disposed := ⟨2026,1,1⟩}]} = .needs datesNeeded := by
  decide +kernel

end TaxLaw.Signed8949
