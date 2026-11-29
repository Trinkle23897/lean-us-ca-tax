import TaxLaw.SourceReading
import TaxLaw.CarryPeriods

namespace TaxLaw.LossReading
open SourceReading Periods

structure CapitalAccount where
  company : Bool
  separate : Bool
  saleOrExchangeGains : Nat
  saleOrExchangeLosses : Nat

def limited (a : CapitalAccount) :=
  History.deductible a.company a.separate a.saleOrExchangeGains a.saleOrExchangeLosses

def individualCeiling (a : CapitalAccount) :=
  let k := if a.separate then 1500 else 3000
  let gain := a.saleOrExchangeGains
  let loss := a.saleOrExchangeLosses
  min gain loss + min (loss - gain) k

theorem allowed_losses (a : CapitalAccount) :
    limited a = if a.company then min a.saleOrExchangeGains a.saleOrExchangeLosses
                else individualCeiling a := by
  unfold limited History.deductible individualCeiling
  split <;> simp_all <;> omega

def deduction : Article "US:1211" :=
  ⟨checked (fun _ => true) (·.company) individualCeiling
     (fun a => min a.saleOrExchangeGains a.saleOrExchangeLosses)
     limited (fun a _ => allowed_losses a)⟩

-- §1222(1)-(4). The holding period after §1223 is compared with
-- ONE YEAR. Recognition is confined to gross income or taxable income.
structure Item where
  saleOrExchangeOfCapitalAsset : Bool
  moreThanOneYear : Bool
  gainInGrossIncome : Nat
  lossInTaxableIncome : Nat

def classified (t : Item) : Capital.Gains :=
  let net := (t.gainInGrossIncome : Int) - t.lossInTaxableIncome
  if !t.saleOrExchangeOfCapitalAsset then ⟨0,0⟩
  else if t.moreThanOneYear then ⟨0,net⟩ else ⟨net,0⟩

theorem recognized_character (t : Item) :
    Rules.Clauses (t.saleOrExchangeOfCapitalAsset) (t.moreThanOneYear)
      ⟨0,0⟩ ⟨(t.gainInGrossIncome : Int) - t.lossInTaxableIncome,0⟩
      ⟨0,(t.gainInGrossIncome : Int) - t.lossInTaxableIncome⟩ (classified t) := by
  unfold Rules.Clauses classified
  grind

structure Year where
  items : List Item
  company : Bool
  mfs : Bool
  -- §1212(a)(1) amounts not already in items.
  oldCompanyShort : Nat

structure Terms where
  shortGain : Nat
  shortLoss : Nat
  longGain : Nat
  longLoss : Nat
  capitalGainNetIncome : Nat
  netCapitalLoss : Nat
  netCapitalGain : Nat
  deriving DecidableEq

def terms (fresh : Capital.Gains) (corp sep : Bool) (old : Nat) : Terms :=
  let g : Capital.Gains := ⟨fresh.short - (if corp then old else 0),fresh.long⟩
  let l := (-(fresh.short + fresh.long)).toNat
  ⟨g.short.toNat,(-g.short).toNat,g.long.toNat,(-g.long).toNat,
    (g.short+g.long).toNat,l - History.deductible corp sep 0 l,g.ncg.toNat⟩

def annualTerms (y : Year) (corp : Bool) : Terms :=
  let xs := y.items.map classified
  terms ⟨(xs.map (·.short)).sum,(xs.map (·.long)).sum⟩ corp y.mfs y.oldCompanyShort

theorem capital_definitions (g : Capital.Gains) (corp sep : Bool) (old : Nat) :
    let t := terms g corp sep old
    t.netCapitalGain = t.longGain - t.shortLoss ∧
    t.netCapitalLoss = (terms g corp sep 0).netCapitalLoss ∧
    (corp → t.netCapitalLoss = (-(g.short+g.long)).toNat) := by
  cases corp <;> simp [terms,Capital.Gains.ncg,History.deductible] <;> omega

def character : Article "US:1222" :=
  ⟨checked (fun _ => true) (·.company) (fun y => annualTerms y false) (fun y => annualTerms y true)
    (fun y => annualTerms y y.company) (by intro y _; cases y.company <;> rfl)⟩

/-- The allocation to §1256 within a mixed capital account is an input.
    It must be a subset of the residue *after* §1212(c)(6)(A).
    Fifths of a dollar avoid rounding 40% and 60% independently. -/
structure Contracts where
  base : PersonLoss
  traceableShortFifths : Nat
  traceableLongFifths : Nat

def attribution (x : Contracts) (p : PersonEffect) : Option (Nat × Nat) :=
  if x.base.estateOrTrust then some (0,0)
  else if x.traceableShortFifths ≤ p.nextFifths.short.toNat ∧
          x.traceableLongFifths ≤ p.nextFifths.long.toNat then
    some (x.traceableShortFifths,x.traceableLongFifths)
  else none

theorem preserves_origin (x : Contracts) (p : PersonEffect) (a b : Nat)
    (yes : attribution x p = some (a,b)) (eligible : x.base.estateOrTrust = false) :
    a = x.traceableShortFifths ∧ b = x.traceableLongFifths ∧
    a ≤ p.nextFifths.short.toNat ∧ b ≤ p.nextFifths.long.toNat := by
  simp only [attribution,eligible,Bool.false_eq_true,↓reduceIte] at yes
  split at yes <;> grind

inductive Case where
  | firm (c : CompanyLoss) | noncorp (p : Contracts)

inductive Effect where
  | business (e : CompanyEffect)
  | household (e : PersonEffect) (fromSection1256 : Option (Nat × Nat))

def household (x : Contracts) (p : PersonEffect) := Effect.household p (attribution x p)

def covered : Case → Bool
  | .firm y => ownLoss y > 0
  | .noncorp x => x.base.g.short + x.base.g.long < 0

def exception : Case → Bool
  | .firm y => y.kind == .ric
  | .noncorp x => backAllowed false x.base

def ordinary : Case → Effect
  | .firm y => .business (standardCompany false y)
  | .noncorp x => household x (afterCarryback x.base ⟨0,0,0⟩)

def special : Case → Effect
  | .firm y => .business (.firstDay (ricFirstDay y.gainsIncludingOrdinaryCarry y.included1212a1))
  | .noncorp x => household x (elected x.base)

def carry : Case → Effect
  | .firm y => .business (company false y)
  | .noncorp x => household x (person false x.base)

theorem split_carry (x : Case) (h : covered x = true) :
    carry x = if exception x then special x else ordinary x := by
  cases x <;> simp only [covered,decide_eq_true_eq] at h <;>
    simp only [carry,exception,ordinary,special,company,person,beq_iff_eq] <;> grind

def carryover : Article "US:1212" := ⟨checked covered exception ordinary special carry split_carry⟩

-- §18155 only denies the deduction of a backward amount. It does
-- not cancel the forward account. §24990.5 expressly switches off
-- four cross-referenced provisions for the company part.
def statePerson : Article "CA:18155" :=
  ⟨direct (fun x : PersonLoss => backAllowed false x) (fun x => (person true x).backDollars.sum)⟩

inductive Provision where
  | a1A | a4 | b | c | other
  deriving DecidableEq

def excluded : Provision → Bool
  | .other => false
  | _ => true

theorem state_company_list (z : Provision) :
    excluded z = true ↔ z = .a1A ∨ z = .a4 ∨ z = .b ∨ z = .c := by cases z <;> simp [excluded]

def stateCompany : Article "CA:24990.5" := ⟨direct excluded (fun _ => false)⟩

structure History53 where
  corporation : Bool
  years : List Minimum.Year
  previousCredits : List Minimum.Other
  regular : Nat
  sec59A : Nat
  tentative : Nat

def allowed (r : Minimum.Regime) (x : History53) : Minimum.Credit :=
  let prior := ((x.previousCredits.filter (Minimum.before r)).map (·.amount)).sum
  Minimum.credit (Minimum.balance r 2025 x.years) (Minimum.headroom r x.regular prior x.sec59A x.tentative)

def claim (x : History53) :=
  allowed (if x.corporation then .federalCompany else .federalPerson) x

theorem recipient (x : History53) :
    claim x = if x.corporation then allowed .federalCompany x else allowed .federalPerson x := by
  unfold claim; split <;> rfl

def minimumCredit : Article "US:53" :=
  ⟨checked (fun _ => true) (·.corporation) (allowed .federalPerson) (allowed .federalCompany) claim
      (fun x _ => recipient x)⟩

-- These are §53(c) amounts. Independent rules (§17039, §23036
-- franchise floor) are applied on the actual state return.
def stateNet : Article "CA:17063" :=
  ⟨direct (fun x => !x.corporation) (allowed .californiaPerson)⟩

def stateRegular : Article "CA:23453" :=
  ⟨direct (fun x => x.corporation) (allowed .californiaCompany)⟩

theorem state_no_beat (x : History53) (n : Nat) :
    allowed .californiaCompany {x with sec59A := n} = allowed .californiaCompany x ∧
    allowed .californiaPerson {x with sec59A := n} = allowed .californiaPerson x := ⟨rfl,rfl⟩

end TaxLaw.LossReading
