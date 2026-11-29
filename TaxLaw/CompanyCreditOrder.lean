import TaxLaw.CreditAdministration
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Credit Capacity2025)
deriving instance Repr,ToJson,FromJson for Credit,Capacity2025
/-- The authority to go below tentative minimum, not the credit's
    own availability dates. Prior-law numbers require the specified
    former enactment. §23630 is separately authorized by §23036.1. -/
def authorizedIn (s : String) (y : Nat) : Bool :=
 match s with
 | "23685" => y ≥ 2011
 | "23689" | "23686" => y ≥ 2014
 | "23695" => y ≥ 2016
 | "23687" => y ≥ 2017
 | "23636" => y ≥ 2020 && y < 2031
 | "23698" => y ≥ 2020
 | "23698.1" => y ≥ 2025
 | "23036.5" => y ≥ 2027
 | "23640" => y ≥ 2026 && y < 2036
 | _ => Conform.statutoryBelow2025 true false s
def underFloor (x : Nat × Credit) :=
  let c := x.2
  c.separateBelowAuthority ||
    (if c.formerCredit then Conform.statutoryBelow2025 true true c.code else authorizedIn c.code x.1)
theorem permitted_at_year (x : Nat × Credit) (v : Bool) :
 some (underFloor x)=some v ↔ (v=true ↔
   x.2.separateBelowAuthority ∨
   (x.2.formerCredit ∧ x.2.code ∈ ["23601","23601.4","23601.5","23609.5","23612","23612.6",
                                    "23622","23623","23623.5","23625","23649"]) ∨
   (¬x.2.formerCredit ∧ authorizedIn x.2.code x.1)) := by
   cases h:x.2.formerCredit <;> cases v <;>
     simp [underFloor,Conform.statutoryBelow2025,h]
theorem permission_2025 (c : Credit) : underFloor (2025,c) = Conform.below true c := by
  unfold underFloor Conform.below
  dsimp only
  cases c.formerCredit <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  unfold authorizedIn
  split <;> simp_all [Conform.statutoryBelow2025]

def orderFrom2025 (x : Nat × Credit) : Option Nat :=
 let y:=x.1
 let s:=x.2.code
 if y<2025 || (s=="23036.5" && y<2027) then none
 else some (
  if s=="18662" then 7 else if s=="23036.5" then 6 else if s=="23698.1" then 5
  else if s=="23453" then 3 else if underFloor x then 4 else if x.2.carry then 2 else 1)
theorem credit_categories (x : Nat × Credit) (v : Nat) :
 orderFrom2025 x=some v ↔ 2025≤x.1 ∧ (x.2.code="23036.5" → 2027≤x.1) ∧
   ((x.2.code="18662" ∧ v=7) ∨ (x.2.code="23036.5" ∧ v=6) ∨
    (x.2.code="23698.1" ∧ v=5) ∨ (x.2.code="23453" ∧ v=3) ∨
    (x.2.code ∉ ["18662","23036.5","23698.1","23453"] ∧
      ((underFloor x ∧ v=4) ∨ (¬underFloor x ∧ v=(if x.2.carry then 2 else 1))))) := by
  simp [orderFrom2025];grind
theorem credit_rank (c : Credit) (h : c.code ≠ "23036.5") :
   orderFrom2025 (2025,c)=some (Conform.rank true c) := by
   simp [orderFrom2025,permission_2025,Conform.rank,h];grind
def permittedNonref (x : Capacity2025) :=
  !x.credit.refundable && x.credit.code != "18662" && x.credit.code != "23036.5"
def oneAtTurn (x : Capacity2025) : Option (Nat × Nat × Nat) :=
 if permittedNonref x then some (Conform.atTurn true x) else none
theorem stop_at_both_limits (x : Capacity2025) (v : Nat × Nat × Nat) :
 oneAtTurn x=some v ↔ permittedNonref x ∧ v.1=Conform.rank true x.credit ∧
  v.2.1≤x.claimed ∧ v.2.1≤x.availableTax-x.franchiseFloor ∧
  v.2.1≤x.remainingDisregardedCap.getD x.claimed ∧
  (¬underFloor (2025,x.credit) → v.2.1≤x.tmtHeadroom) ∧
  (v.2.1=x.claimed ∨ v.2.1=x.availableTax-x.franchiseFloor ∨
    v.2.1=x.remainingDisregardedCap.getD x.claimed ∨
    (¬underFloor (2025,x.credit) ∧ v.2.1=x.tmtHeadroom)) ∧
  v.2.2=(if x.credit.carry then x.claimed-v.2.1 else 0) := by
  rw [permission_2025]
  rcases v with ⟨r,v,w⟩
  cases b:Conform.below true x.credit <;> simp [oneAtTurn,Conform.atTurn,Conform.usable,b] <;> grind
end TaxLaw.ConstructionLaw
