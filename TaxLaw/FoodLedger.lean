import TaxLaw.CounterExemption
namespace TaxLaw.Dine
open Lean
-- A ticket can summarize identical sales. Use separate rows for
-- separately priced items and one row for a single established
-- combination price. No denominator depends on the 80% result.
structure Ticket where
  shop : Site
  sale : Sale
  cents : Nat
  resale : Bool
  otherExemption : Bool
  deriving ToJson, FromJson, Repr

def actualSize (s : Serving) := s.containerMilliFlOz != some 0 && s.bulkCandyMilliOz != some 0

def bucket (t : Ticket) : Option Totals :=
  let s := t.sale
  let n := t.cents
  if s.vending || !actualSize s.serving then none else
  match foodProduct s.item with
  | none => none
  | some false => some ⟨0,0,0,n,0⟩
  | some true =>
    if !s.humanConsumption then none
    else if t.resale then some ⟨0,0,n,0,0⟩
    else if specified s && !t.otherExemption then some ⟨n,0,0,0,0⟩
    else if !specified s && !admission s.door && s.toGo && !suitable s.serving then some ⟨0,0,0,0,n⟩
    else some ⟨0,n,0,0,0⟩

theorem once_only (t : Ticket) (v : Totals) (h : bucket t = some v) :
    v.gross + v.unsuitableColdToGo = t.cents ∧
    (v.specifiedRetail > 0 → !t.resale && !t.otherExemption && specified t.sale) := by
  unfold bucket at h
  simp only [Totals.gross,Totals.food,Totals.retail]
  grind

def post (s : Site) : List Ticket → Option Totals
  | [] => some ⟨0,0,0,0,0⟩
  | t::xs => if t.shop ≠ s then post s xs
    else (bucket t).bind fun a => (post s xs).map (plus a)

theorem no_cross_site (s : Site) (t : Ticket) (ts : List Ticket) (outside : t.shop ≠ s) :
    post s (t::ts) = post s ts := by simp [post,outside]

theorem missing_local_ticket (s : Site) (t : Ticket) (ts : List Ticket)
    (here : t.shop = s) (openItem : bucket t = none) : post s (t::ts) = none := by
  simp [post,here,openItem]

def receipts (s : Site) (ts : List Ticket) :=
  (ts.map (fun t => if t.shop = s then t.cents else 0)).sum

theorem every_cent (s : Site) (ts : List Ticket) (v : Totals) (recorded : post s ts = some v) :
    v.gross + v.unsuitableColdToGo = receipts s ts := by
  induction ts generalizing v with
  | nil => cases recorded; rfl
  | cons t ts ih =>
    by_cases here : t.shop = s
    · simp only [post,here,ne_eq,not_true_eq_false,↓reduceIte,Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at recorded
      obtain ⟨a,h,b,k,rfl⟩ := recorded
      have first := (once_only t a h).1
      have rest := ih b k
      simp only [receipts,List.map_cons,List.sum_cons,here,ite_true,Totals.gross,Totals.food,Totals.retail,plus] at *
      omega
    · rw [no_cross_site _ _ _ here] at recorded
      simpa [receipts,here] using ih _ recorded

inductive History where
  | notEstablished
  | amounts (operations : List Operation)
  | tickets (transactions : List Ticket)
  deriving ToJson, FromJson, Repr

def History.totals (site : Site) : History → Option Totals
  | .notEstablished => none
  | .amounts xs => some (collect site xs)
  | .tickets xs => post site xs
end TaxLaw.Dine
