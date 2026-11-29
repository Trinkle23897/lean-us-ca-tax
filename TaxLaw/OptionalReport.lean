import TaxLaw.OptionalHousehold
namespace TaxLaw.OptionalSales
open Lean
def actualReceipts (r : Record) := (r.charges.map actual).sum

def ofHome (x : Charge) : Bool :=
  match x.item with | .home .. => true | _ => false

-- Amount elected before the SALT limit. Review any partial disallowance
-- before adjusting basis. This does not fix California basis.
def homeTax (r : Record) (itemized : Bool) : Nat :=
  if !itemized then 0 else
  let xs := r.charges.filter ofHome
  match r.election with
  | .income => 0
  | .receipts => (xs.map actual).sum
  | .table => line7 xs

theorem basis_review (r : Record) :
    homeTax r false = 0 ∧ homeTax {r with election := .income} true = 0 ∧
    homeTax {r with election := .table} true = line7 (r.charges.filter ofHome) := ⟨rfl,rfl,rfl⟩

def elect (r : Record) (sales : Nat) : SALT.Election :=
  match r.election with
  | .income => .income
  | .receipts => .verifiedReceiptCents (actualReceipts r)
  | .table => .tables sales []

theorem only_one (r : Record) (sales ordinary : Nat) :
    SALT.chosen ordinary (elect r sales) =
      if r.election = .income then ordinary
      else if r.election = .table then sales else (actualReceipts r + 50)/100 := by
  unfold elect; split <;> simp_all [SALT.chosen]

structure Sheet where
  income : Nat
  familySize : Nat
  rowBegins : Nat
  parts : List Part
  stateAnnualDollarDays : Nat
  localDollarsNum : Int
  localDollarsDen : Nat
  supplementCents : Nat
  tableDollars : Nat
  receiptsCents : Option Nat
  deriving Repr,ToJson,DecidableEq

def report (y k : Nat) (r : Record) (ps : List Part) : Sheet :=
  let extra := line7 r.charges
  let l := line6 ps
  ⟨y,k+1,lower (band y),ps,line1 ps,l.num,l.den,extra,finalDollars (totalSales ps extra),
    if r.fullActualReceiptsVerified then some (actualReceipts r) else none⟩

structure Request where
  family : Facts
  record : Record
  deriving Repr,ToJson,FromJson

def lookup (x : Request) :=
  year (totalIncome x.family.agi x.family.excluded).toNat (covered x.family)
    x.record.firstDayHere x.record.changes

def worksheet (x : Request) : Except String Sheet :=
  if !usable x.family x.record then
    .error "Review table income, family, spousal election, receipts, refunds and duplicates"
  else match lookup x with
    | none => .error "Verify 2025 move dates, rate source and the local table jurisdiction"
    | some ps =>
      if ratioMoves ps then
        .error "Proration of varying local rates in a part-year ratio state requires review"
      else .ok (report (totalIncome x.family.agi x.family.excluded).toNat
        (covered x.family) x.record ps)

theorem traceable (x : Request) (a : Sheet) (ok : worksheet x = .ok a) :
    usable x.family x.record ∧ lookup x = some a.parts ∧
    (a.parts.map Part.weight).sum = 365 ∧
    a.tableDollars = finalDollars (totalSales a.parts (line7 x.record.charges)) ∧
    (x.record.charges.map Charge.id).Nodup := by
  unfold worksheet at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rename_i ps l _
  have t := (year_once _ _ _ _ _ l).1
  have vetted : usable x.family x.record := by grind
  refine ⟨vetted,l,t,rfl,?_⟩
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq] at vetted
  exact vetted.2
end TaxLaw.OptionalSales
