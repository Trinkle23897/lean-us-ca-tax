import TaxLaw.ListedChild
import TaxLaw.Investment
namespace TaxLaw.Lists
open Lean
open Investment TaxCode.Individual

theorem fixed_excess (i j : Nat) (x y : Int) :
    read (.quantity .excessIfAny) [i,j] (pair i j x y) =
      .resolved (.amount ⟨(x-y).toNat,1⟩) := by
  simp [read,select,pair,Values.positions,amount,Operator.arityOk]

theorem smaller_pair (i j a b : Nat) :
    read (.quantity .lesser) [i,j] (pair i j a b) = .resolved (.amount ⟨(min a b:Nat),1⟩) := by
  simp [read,select,pair,Values.positions,amount,Operator.arityOk]
  omega

-- Separate the three categories in §1411(c)(1)(A) on a reconciled
-- net-income ledger. An allowable net disposition loss is a deduction
-- rather than a negative statutory "net gain" (Reg. §1.1411-4).
def buckets (es : List Entry) : Int × Int × Int :=
  match es with
  | [] => (0,0,0)
  | e::rest =>
    let (p,b,g) := buckets rest
    match e.item with
    | .receipt .. => (income e+p,b,g)
    | .business .. => (p,income e+b,g)
    | .disposition .. | .activeInterest .. => (p,b,income e+g)
    | .distribution .. => (p,b,g)

theorem reconciliation (es : List Entry) :
    let v := buckets es
    v.1+v.2.1+v.2.2 = (es.map income).sum ∧ 0 ≤ v.1 ∧ 0 ≤ v.2.1 := by
  induction es with
  | nil => decide
  | cons e es ih =>
    rcases e with ⟨item,taxed⟩
    cases item <;> simp [buckets,income,includible] <;> grind

def receipts (l : Ledger) :=
  let v := buckets l.entries
  v.1 + v.2.1 + max v.2.2 0

def deductions (l : Ledger) :=
  (l.allowedAllocable : Int) + max 0 (-(buckets l.entries).2.2)

def components (l : Ledger) : Evidence :=
  let v := buckets l.entries
  ⟨some true,.amounts 1 [(18,v.1),(19,v.2.1),(20,max v.2.2 0)]⟩

theorem investment_net (l : Ledger) :
    read (.quantity .sum) [18,19,20] (components l) = .resolved (.amount ⟨receipts l,1⟩) ∧
    read (.quantity .excessIfAny) [17,21] (pair 17 21 (receipts l) (deductions l)) =
      .resolved (.amount ⟨net l,1⟩) := by
  constructor
  · simp [read,select,Values.positions,Operator.arityOk,components,amount,receipts]
  · have h := (reconciliation l.entries).1
    rw [fixed_excess]
    have eqn : (receipts l - deductions l).toNat = net l := by
      simp only [net,receipts,deductions]; omega
    rw [eqn]

theorem investment_base (f : Filing) (agi : Int) (foreign paid nii : Nat) :
    let m := adjusted agi foreign paid
    let threshold := A.niitThreshold f
    let over := (m-threshold).toNat
    let person := Subject.filer f agi foreign paid
    read (.quantity .excessIfAny) [4,5] (pair 4 5 m threshold) = .resolved (.amount ⟨over,1⟩) ∧
    read (.quantity .lesser) [2,3] (pair 2 3 nii over) = .resolved (.amount ⟨base person nii,1⟩) ∧
    due person nii = dollars (base person nii) := ⟨fixed_excess ..,smaller_pair ..,rfl⟩

theorem fiduciary_base (a : Int) (reduction nii : Nat) (charitable : Bool) :
    let s := Subject.trust a reduction charitable
    let undistributed := nii - reduction
    let over := (a-15650).toNat
    read (.quantity .excessIfAny) [9,10] (pair 9 10 a 15650) = .resolved (.amount ⟨over,1⟩) ∧
    read (.quantity .lesser) [7,8] (pair 7 8 undistributed over) = .resolved (.amount ⟨base s nii,1⟩) ∧
    due s nii = if charitable then 0 else due (.estate a reduction) nii := by
  exact ⟨fixed_excess ..,smaller_pair ..,by cases charitable <;> rfl⟩

def carveouts (s : Subject) : Evidence :=
  let c := match s with | .trust _ _ charitable => charitable | _ => false
  ⟨some true,.checks [(35,some (s == .nonresidentAlien)),(36,some c)]⟩

theorem carved_out (s : Subject) :
    (read (.logic .barsAny) [35,36] (carveouts s) = .resolved (.test .exceptionApplies) ↔ exempt s) ∧
    (exempt s → ∀ n, due s n = 0) := by
  constructor
  · have either (a b : Bool) :
        read (.logic .barsAny) [35,36] ⟨some true,.checks [(35,some a),(36,some b)]⟩ =
          .resolved (.test .exceptionApplies) ↔ a ∨ b := by
        cases a <;> cases b <;> decide +kernel
    simp only [carveouts,either]
    cases s <;> simp [exempt]
  · intro h n; simp [due,h]
end TaxLaw.Lists
