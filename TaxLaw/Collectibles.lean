import TaxLaw.RatesCombined
namespace TaxLaw.PersonalLaw
open Lean
open TaxCode.Individual

inductive CoinClass where
  | gold5112a (paragraph : Nat)
  | silver5112e | platinum5112k | stateIssued | other
  deriving ToJson, FromJson, Repr, DecidableEq

inductive Metal where
  | gold | silver | platinum | palladium | other
  deriving ToJson, FromJson, Repr, DecidableEq

inductive Asset where
  | art | rug | antique | gem | metal | stamp | alcohol
  | coin (kind : CoinClass)
  | bullion (metal : Metal) (meetsContractMinimum trusteePhysicalPossession : Bool)
  | otherTangible (secretarySpecified : Bool)
  | other
  deriving ToJson, FromJson, Repr, DecidableEq

-- §408(m)(2). The §408(m)(3) exception does NOT carry into
-- §1(h)(5). Other custodial, self-dealing and distribution
-- rules are outside this particular retirement-account inquiry.
def collectible : Asset → Bool
  | .other => false
  | .otherTangible b => b
  | _ => true

def excepted408 : Asset → Bool
  | .coin (.gold5112a n) => 7 ≤ n && n ≤ 10
  | .coin .silver5112e | .coin .platinum5112k | .coin .stateIssued => true
  | .bullion m contract custody => m != .other && contract && custody
  | _ => false

inductive Account where
  | taxable | IRA | individuallyDirected401a | other
  deriving DecidableEq, ToJson, FromJson, Repr

def deemed (acct : Account) (z : Asset) (cost : Nat) :=
  if (acct == .IRA || acct == .individuallyDirected401a) && collectible z && !excepted408 z
    then some cost else none

theorem retirement_distribution (acct : Account) (z : Asset) (cost : Nat) :
    Rules.Clauses ((acct = .IRA ∨ acct = .individuallyDirected401a) ∧ collectible z)
      (excepted408 z) none (some cost) none (deemed acct z cost) := by
  simp only [Rules.Clauses,deemed]; grind

theorem metal_conditions (n : Nat) (m : Metal) (fine custody : Bool) :
    (excepted408 (.coin (.gold5112a n)) = true ↔ n=7 ∨ n=8 ∨ n=9 ∨ n=10) ∧
    (excepted408 (.bullion m fine custody) = true ↔ m ≠ .other ∧ fine ∧ custody) ∧
    collectible (.coin (.gold5112a n)) ∧ collectible (.bullion m fine custody) := by
  simp [excepted408,collectible,and_assoc]
  omega

-- Use taxable recognized gain or allowable loss only. This
-- case is the direct sale, not the sale of a fund interest.
def to28 (x : Asset) (capital long : Bool) (recognized : Int) :=
  if capital && long && collectible x then recognized else 0

theorem coin_limits (c : CoinClass) (cost : Nat) (profit : Int) :
    let x := Asset.coin c
    (deemed .IRA x cost = none ↔ excepted408 x) ∧
    to28 x true true profit = profit ∧ to28 x true false profit = 0 := by
  simp [deemed,to28,collectible]

theorem classification (x : Asset) (capital long : Bool) (net : Int) :
    Rules.Clauses (capital ∧ collectible x) (long = false) 0 net 0 (to28 x capital long net) := by
  simp only [Rules.Clauses,to28]; grind

inductive Entity where
  | ric | reit | sCorp | partnership | estate | nonGrantorTrust | grantorTrust
  | commonTrustFund | qef1295 | other
  deriving ToJson, FromJson, DecidableEq, Repr

structure Directions where
  secretaryMayRegulateAndRequireReporting : Bool
  allocateUnder1231FormsAndRegulations : Bool
  applyRuleSimilarTo904b2B : Bool
  deriving Repr, ToJson, DecidableEq

def directions (e : Entity) (recapture1231c differential : Nat) : Directions :=
  ⟨e != .other,recapture1231c > 0,differential > 0⟩

theorem delegated (e : Entity) (o d : Nat) :
    let r := directions e o d
    (r.secretaryMayRegulateAndRequireReporting = true ↔
      e = .ric ∨ e = .reit ∨ e = .sCorp ∨ e = .partnership ∨ e = .estate ∨
      e = .nonGrantorTrust ∨ e = .grantorTrust ∨ e = .commonTrustFund ∨ e = .qef1295) ∧
    (r.allocateUnder1231FormsAndRegulations = true ↔ o > 0) ∧
    (r.applyRuleSimilarTo904b2B = true ↔ d > 0) := by
  cases e <;> simp [directions]
end TaxLaw.PersonalLaw
