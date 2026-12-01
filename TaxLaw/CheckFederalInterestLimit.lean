import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalPartnerInterest

namespace TaxLaw.CheckFederalInterestLimit
open Lean StatutoryCheck

open CheckFederalInterestBusinesses
open Interest (Entity)
open CheckFederalPartnerInterest (Share Amounts)
open CheckFederalEnergyCosts (Money cash cents)

structure Year where
  filer : Entity
  test : ReceiptsTest
  activities : List Activity
  carryAvailableAfter382Cents : Nat
  -- Form 8990, line 6: tentative tax income before §163(j), no
  -- deduction of carryovers. The exempt partnership net stays in
  -- line 6; only NON-exempt pass-through items are removed.
  tentative6 : Int
  nonbusinessAndExceptedNet : Int
  nonexemptPassThroughNet : Int
  nol172 : Nat
  allowed199A : Nat
  depreciationAmortizationDepletion : Nat
  otherSignedRegulatoryAdjustments : Int
  partnerships : List Share
  sCorporationExcessTaxableIncome : Nat
  sCorporationExcessInterestIncome : Nat
  deriving Repr, ToJson, FromJson

def accounts (x : Year) := x.activities.foldl (record (x.filer == .c)) {}

def modifications (x : Year) (a : Accounts) (pass : Nat) : Interest.IncomeAdjustments :=
  ⟨x.tentative6,a.currentCents,a.floorInterestCents,a.interestIncomeCents,
    x.nonbusinessAndExceptedNet+x.nonexemptPassThroughNet,x.nol172,x.allowed199A,
    x.depreciationAmortizationDepletion,x.otherSignedRegulatoryAdjustments+pass⟩

def adjusted (x : Year) (a : Accounts) (pass : Nat) :=
  Interest.ati (modifications x a pass)

def statutoryIncome (x : Year) (a : Accounts) (pass : Nat) :=
  let additions := x.nol172+x.allowed199A+x.depreciationAmortizationDepletion+pass+a.currentCents
  x.tentative6 - x.nonexemptPassThroughNet - x.nonbusinessAndExceptedNet +
    x.otherSignedRegulatoryAdjustments + (additions : Int) -
    (a.interestIncomeCents+a.floorInterestCents : Nat)

theorem ebitda2025 (x : Year) (a : Accounts) (pass : Nat) :
    adjusted x a pass = statutoryIncome x a pass := by
  simp [adjusted,modifications,Interest.ati,statutoryIncome]
  omega

-- Exact cent tenths accommodate a 30% limit; excess taxable
-- income is retained as a fraction with denominator 3.
structure Sheet where
  tentativeAdjustedCents : Int
  limitTenths : Option Nat
  permittedTenths : Nat
  entityCarryTenths : Nat
  partnershipExcessInterestExpenseTenths : Nat
  excessTaxableIncome : Money
  excessInterestIncomeCents : Nat
  deriving Repr, DecidableEq, ToJson

def passThrough (e : Entity) := e == .partnership || e == .s

def calculate (e : Entity) (exempt : Bool) (ati : Int) (expense income floor : Nat) : Sheet :=
  let room := 3*ati.toNat
  let limit := room+10*(floor+income)
  let use := if exempt then 10*expense else min (10*expense) limit
  let ebie := 10*expense-use
  let allocated := !exempt && passThrough e
  let eti := if allocated then room-10*(expense-floor-income) else 0
  let ebii := if allocated then income-(expense-floor) else 0
  ⟨ati,if exempt then none else some limit,use,if e == .partnership then 0 else ebie,
    if e == .partnership then ebie else 0,cash (cents eti/3),ebii⟩

def form8990 (e : Entity) (exempt : Bool) (ti : Int) (expense income floor : Nat) : Sheet :=
  let line26 := (ti*3).toNat
  let denied := if exempt then 0 else expense*10 - (10*income+line26+10*floor)
  let line33 := 10*(expense-(income+floor))
  let allocated := exempt = false ∧ (e = .s ∨ e = .partnership)
  let unused := if allocated then line26-line33 else 0
  let eti := if line26 = 0 then 0 else unused
  ⟨ti,if exempt then none else some (10*income+line26+10*floor),
    expense*10-denied, if e ≠ .partnership then denied else 0,
    if e = .partnership then denied else 0,cash (cents eti / 3),
    if allocated then income+floor-expense else 0⟩

theorem entity_not_owner (e : Entity) (b : Bool) (a : Int) (p i f : Nat) (h : f ≤ p) :
    calculate e b a p i f = form8990 e b a p i f := by
  have conversion : (a*3).toNat = 3*a.toNat := by omega
  simp only [calculate,form8990,conversion,passThrough]
  grind

-- Line 36 gives ATI * (unused capacity / .30 ATI).
-- Equivalence by cross multiplication avoids premature rounding.
theorem unused_ratio (ati available : Rat) (h : ati ≠ 0) :
    available / 3 = ati * ((available/10) / (3*ati/10)) := by grind

def owners (x : Year) := x.partnerships.map CheckFederalPartnerInterest.amounts

structure Result where
  accounts : Accounts
  classifications : List Group
  partners : List Amounts
  nonExcepted : Sheet
  deriving Repr, DecidableEq, ToJson

def combine (x : Year) (exempt : Bool) (ps : List Amounts)
    (income : Year → Accounts → Nat → Int)
    (work : Entity → Bool → Int → Nat → Nat → Nat → Sheet) : Result :=
  let a := accounts x
  let paid := a.currentCents+x.carryAvailableAfter382Cents+(ps.map Amounts.treatedAsExpense).sum
  let received := a.interestIncomeCents+x.sCorporationExcessInterestIncome+(ps.map Amounts.addInterestIncome).sum
  let eti := x.sCorporationExcessTaxableIncome+(ps.map Amounts.addATI).sum
  ⟨a,x.activities.map (fun t => group (x.filer == .c) t.kind),ps,
    work x.filer exempt (income x a eti) paid received a.floorInterestCents⟩

def year (x : Year) (exempt : Bool) := combine x exempt (owners x) adjusted calculate

def prescribed (x : Year) (exempt : Bool) :=
  combine x exempt (x.partnerships.map CheckFederalPartnerInterest.claims) statutoryIncome form8990

theorem combined (x : Year) (s : Bool) (h : (accounts x).floorInterestCents ≤ (accounts x).currentCents) :
    year x s = prescribed x s := by
  simp only [year,prescribed,combine,owners,funext CheckFederalPartnerInterest.separate_source_and_basis,ebitda2025]
  congr 1
  apply entity_not_owner
  omega
def valid (x : Year) :=
  (accounts x).floorInterestCents ≤ (accounts x).currentCents &&
    (x.filer != .partnership || x.carryAvailableAfter382Cents == 0) &&
    x.activities.all (fun a => a.capitalizedCents ≤ a.beforeCapitalizationCents &&
      floorInterest a ≤ current a) &&
    x.partnerships.all CheckFederalPartnerInterest.valid &&
    decide ((x.partnerships.map Share.partnership).Nodup)

def allExcepted (x : Year) :=
  x.activities.all (fun t => group (x.filer == .c) t.kind != .subject) &&
    x.partnerships.isEmpty && x.carryAvailableAfter382Cents == 0 &&
    x.sCorporationExcessTaxableIncome+x.sCorporationExcessInterestIncome == 0

def review := "核对资本化、库存融资、§704(d) 后各合伙分配及各来源是否重复"
def history := "核对 §448(c) 聚合组近三年营业总额与成立时间"

def run (x : Year) : Outcome Result :=
  if !valid x then .needs review
  else if allExcepted x then .special (year x true)
  else match small x.test with
    | none => .needs history
    | some true => .special (year x true)
    | some false => .ordinary (year x false)

def law (x : Year) (y : Outcome Result) :=
  (valid x = false ∧ y = .needs review) ∨
  (valid x ∧ (((allExcepted x ∨ grossLimit x.test true) ∧ y = .special (prescribed x true)) ∨
    (allExcepted x = false ∧
      ((grossLimit x.test false ∧ y = .ordinary (prescribed x false)) ∨
       (¬grossLimit x.test false ∧ ¬grossLimit x.test true ∧ y = .needs history)))))

theorem agrees (x : Year) (y : Outcome Result) : run x = y ↔ law x y := by
  by_cases h : valid x
  · have ha : (accounts x).floorInterestCents ≤ (accounts x).currentCents := by
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1.1.1.1
    simp only [run,law,← receipts_or_shelter,← combined x _ ha,h]
    cases allExcepted x <;> cases small x.test <;> simp <;> grind
  · simp [run,law,h]
    exact eq_comm

def exampleYear : Year :=
  ⟨.partnership,⟨true,none⟩,[⟨.regular,650001,50000,50000,
      [⟨.camper true true,true,true,80000⟩]⟩,
    ⟨.realProperty469c7C .timelyAndContinuing,50000,0,0,[]⟩],
    0,230000,0,0,0,0,300000,0,[],0,0⟩

theorem rvs_and_partner_allocation :
    (year exampleYear false).nonExcepted =
      ⟨1000001,some 4300003,4300003,0,1700007,⟨0,1⟩,0⟩ ∧
    (year {exampleYear with filer := .s} false).nonExcepted.entityCarryTenths = 1700007 ∧
    (year exampleYear true).nonExcepted.permittedTenths = 6000010 ∧
    (calculate .partnership false 100000 25000 12000 0).excessTaxableIncome = ⟨170000,3⟩ ∧
    (calculate .s false (-500) 17000 20000 1000).excessInterestIncomeCents = 4000 ∧
    run {exampleYear with test := ⟨false,none⟩} = .needs history := by decide +kernel

end TaxLaw.CheckFederalInterestLimit
