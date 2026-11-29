import TaxLaw.PteRollforward
namespace TaxLaw.PteLedger
open Lean
open Quoted
open California (Claims StateLine CreditUse)
open TaxCode.Individual (Household)

def room (r : CreditUse) := r.left+r.pte
def change (r : CreditUse) (claim : Nat) : CreditUse :=
  let use := min (room r) (claim : Int)
  {r with pte := use, left := room r-use}

theorem substitute (c : Claims) (care below reg tmt agi : Int) (claim : Nat) :
    let r := California.creditsUsed c care below reg tmt agi
    room r ≥ 0 ∧ California.creditsUsed {c with pte := claim} care below reg tmt agi = change r claim := by
  dsimp only [California.creditsUsed,change,room]
  constructor
  · omega
  · simp only [Int.sub_add_cancel]

def amend (r : StateLine) (claim : Nat) : StateLine :=
  let u := change r.creditsUsed claim
  let difference := u.left - r.creditsUsed.left
  { r with creditsUsed := u, totalTax := r.totalTax+difference, netTax := r.netTax+difference }

def replacePte (c : California.Facts) (claim : Nat) :=
  {c with claims := {c.claims with pte := claim}}

-- This is the *whole* 540 calculation, including AMT and other taxes.
set_option maxHeartbeats 800000 in
theorem return_recomputed (h : Household) (c : California.Facts) (agi ss : Int)
    (choice : Option Bool) (claim : Nat) :
    California.individual h (replacePte c claim) agi ss choice =
      amend (California.individual h c agi ss choice) claim := by
  simp only [amend,replacePte,California.individual,(substitute _ _ _ _ _ _ claim).2]
  have tax (x y z a b : Int) : x+z+a+b = y+z+a+b+(x-y) := by omega
  have after (x y z a b e f g u : Int) :
      x+z+a+b-e-f-g-u = y+z+a+b-e-f-g-u+(x-y) := by omega
  congr 1
  · exact tax _ _ _ _ _
  · exact after _ _ _ _ _ _ _ _ _

theorem cannot_offset_surtax (r : StateLine) (claim : Nat) :
    let s := amend r claim
    s.amt = r.amt ∧ s.behavioralHealthTax = r.behavioralHealthTax ∧
    s.creditsUsed.otherState = r.creditsUsed.otherState ∧
    s.netTax + s.creditsUsed.pte = r.netTax + r.creditsUsed.pte := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [amend,change,room]
  omega
end TaxLaw.PteLedger
