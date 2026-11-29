import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.ExtraPay
open TaxCode.Individual SourceReading Lean

/-- TTOC codes, 26 CFR 1.224-1(h), TD 10044. The occupation
    description, not the job title or the SOC code, must also match. -/
def listed (n : Nat) :=
  (101 ≤ n && n ≤ 110) || (201 ≤ n && n ≤ 211) || (301 ≤ n && n ≤ 304) ||
  (401 ≤ n && n ≤ 409) || (501 ≤ n && n ≤ 510) || (601 ≤ n && n ≤ 611) ||
  (701 ≤ n && n ≤ 706) || (801 ≤ n && n ≤ 810)

inductive Medium where
  | moneyOrCashSettlement | readilyExchangeableFixedAmount | digitalAsset | other
  deriving Repr, DecidableEq, FromJson, ToJson

structure Tip where
  code : Nat
  workMatchesDescription : Bool
  medium : Medium
  voluntaryNegotiationFreeChosenByPayor : Bool
  recharacterizedOrDisqualifiedServices : Bool
  employerUltimatePayorOrDirectOwnershipBar : Bool
  shared : Bool
  managerOrSupervisor : Bool
  specifiedServiceBusiness : Bool
  confirmedTransitionRelief : Bool
  reportedOrAllowed2025Method : Bool
  retained : Nat
  deriving Repr, FromJson, ToJson

def cash (t : Tip) :=
  t.medium == .moneyOrCashSettlement || t.medium == .readilyExchangeableFixedAmount
def qualifyingTip (employee : Bool) (t : Tip) :=
  listed t.code && t.workMatchesDescription && cash t &&
  t.voluntaryNegotiationFreeChosenByPayor && !t.recharacterizedOrDisqualifiedServices &&
  !t.employerUltimatePayorOrDirectOwnershipBar && (!t.shared || (employee && !t.managerOrSupervisor)) &&
  (!t.specifiedServiceBusiness || t.confirmedTransitionRelief) && t.reportedOrAllowed2025Method
def selected (employee : Bool) (t : Tip) := if qualifyingTip employee t then t.retained else 0

theorem no_required_charge (e : Bool) (t : Tip) (h : t.voluntaryNegotiationFreeChosenByPayor = false) :
    selected e t = 0 := by simp [selected,qualifyingTip,h]

theorem no_shared_manager (t : Tip) (h : t.managerOrSupervisor = true) (p : t.shared = true) :
    selected true t = 0 := by simp [selected,qualifyingTip,h,p]

structure Service where
  tips : List Tip
  /-- None for an employee. Some for one nonemployee business. -/
  netBefore224 : Option Int
  deriving Repr, ToJson, FromJson

def qualifying (s : Service) :=
  let v := (s.tips.map (selected s.netBefore224.isNone)).sum
  match s.netBefore224 with
  | none => v
  | some n => min n.toNat v

theorem separate_business (s : Service) (v : Int) (h : s.netBefore224 = some v) :
    qualifying s ≤ v.toNat := by simp [qualifying,h]; omega

inductive PayLine where
  | requiredPremium | entireTimeAndHalf | premiumDouble | entireDouble
  deriving DecidableEq, Repr, FromJson, ToJson

structure Shift where
  flsaSection7RequiresPremium : Bool
  statementOrPermissible2025Method : Bool
  qualifiedTip : Bool
  basis : PayLine
  amount : Nat
  deriving Repr, FromJson, ToJson

/-- Twelfths retain exact fractions across all W-2s. Dollar
    inputs include only the FLSA hours in each payroll category. -/
def premium (x : Shift) :=
  if x.flsaSection7RequiresPremium && x.statementOrPermissible2025Method && !x.qualifiedTip then
    x.amount * match x.basis with
      | .requiredPremium => 12
      | .entireTimeAndHalf => 4
      | .premiumDouble => 6
      | .entireDouble => 3
  else 0

theorem state_only (x : Shift) (h : x.flsaSection7RequiresPremium = false ∨ x.qualifiedTip = true) :
    premium x = 0 := by rcases h with h | h <;> simp [premium,h]

theorem two_statements (d : Nat) :
    premium ⟨true,true,false,.entireDouble,2*d⟩ = premium ⟨true,true,false,.premiumDouble,d⟩ := by
  simp [premium]; omega

structure Worker where
  validEmploymentSSNOnReturn : Bool
  sources : List Service
  overtime : List Shift
  deriving Repr, FromJson, ToJson

def amounts (w : Worker) : Nat × Nat :=
  if !w.validEmploymentSSNOnReturn then (0,0) else
    ((w.sources.map qualifying).sum, (w.overtime.map premium).sum)

structure Pair where
  year : Nat
  filing : Filing
  head : Worker
  spouse : Option Worker
  modifiedAGI : Int

def combined (p : Pair) :=
  let (t,o) := amounts p.head
  let (a,b) := (p.spouse.map amounts).getD (0,0)
  (t+a,(o+b+6)/12)
def openPeriod (p : Pair) :=
  2025 ≤ p.year && p.year ≤ 2028 && (p.spouse.isNone || p.filing == .mfj)
def permitted (tip : Bool) (p : Pair) :=
  let (t,o) := combined p
  let h : Household := {filing := p.filing, head := {age := 35}, qualifiedTips := t, qualifiedOvertime := o}
  if tip then B.tipsDeduction h p.modifiedAGI else B.overtimeDeduction h p.modifiedAGI

def tips : Article "US:224" := ⟨direct (fun p => openPeriod p && p.year == 2025) (permitted true)⟩
def extraHours : Article "US:225" := ⟨direct (fun p => openPeriod p && p.year == 2025) (permitted false)⟩

end TaxLaw.ExtraPay
