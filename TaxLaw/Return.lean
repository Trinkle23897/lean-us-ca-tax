import TaxLaw.Home
import TaxLaw.PassThrough
import TaxLaw.Payments

namespace TaxLaw
open Lean

/-- Each event is entered once. Ordinary payroll already includes the
    owner's salary. Read the exclusions of every selected method. -/
structure Return where
  income : Personal.Input
  residenceSale : Option Home.Sale := none
  business : Option PassThrough.SoleBusiness := none
  payments : Option Payments.Prepaid := none
  deriving Repr, ToJson, FromJson

structure Receipt where
  owner : Personal.Output
  home : Option Home.Amounts
  business : Option PassThrough.Inclusion
  unusedPte2025 : Option Nat
  settlement : Option Payments.Both
  deriving Repr, ToJson

private def addEvent (x : Personal.Input) (event : Option α)
    (apply : Personal.Input → α → Except String (β × Personal.Input)) :
    Except String (Option β × Personal.Input) := do
  match event with
  | none => return (none,x)
  | some e =>
    let (amounts, input) ← apply x e
    return (some amounts, input)

def file (r : Return) : Except String Receipt := do
  California.checkScope r.income.base.year r.income.base.unresolved
  let (b, x) ← addEvent r.income r.business PassThrough.includeBusiness
  let (s, input) ← addEvent x r.residenceSale Home.includeSale
  let tax ← Personal.calculate input
  let payments ← r.payments.mapM (Payments.reconcile input tax)
  let unused := b.map (fun k => k.californiaOwnerCredit - tax.california.creditsUsed.pte.toNat)
  return ⟨tax,s,b,unused,payments⟩

theorem no_result (r : Return) (reason : String)
    (h : California.checkScope r.income.base.year r.income.base.unresolved = .error reason) :
    file r = .error reason := by unfold file; rw [h]; rfl

theorem pte_split (ownerCredit used : Nat) (h : used ≤ ownerCredit) :
    used + (ownerCredit - used) = ownerCredit := Nat.add_sub_of_le h

end TaxLaw
