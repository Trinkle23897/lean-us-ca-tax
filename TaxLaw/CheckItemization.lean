import TaxLaw.StatutoryCheck
import TaxLaw.Deductible

/- 2025 resident worksheet. The same IRC section number points to two
   different versions. RTC §17077(d) switches off the earlier §68(f). -/
namespace TaxLaw.CheckItemization
open Lean StatutoryCheck California TaxCode.Individual

structure Items where
  yearBegins : Date
  estateOrTrust : Bool
  filing : Filing
  federalAGI : Int
  federalItemsAfterOtherLimits : Nat
  stateItemsAfterOtherLimits : Nat
  scheduleAMedical : Nat
  scheduleAInvestmentInterest : Nat
  scheduleACasualtyOrTheft : Nat
  scheduleAGambling : Nat
  deriving Repr, FromJson, ToJson

def excluded (q : Items) : Int :=
  q.scheduleAMedical + q.scheduleAInvestmentInterest + q.scheduleACasualtyOrTheft + q.scheduleAGambling

def cap (q : Items) : Int := max 0 (80 * (q.stateItemsAfterOtherLimits - excluded q))
def phase (q : Items) : Int := max 0 (6 * (q.federalAGI - California.threshold q.filing))

/-- Whole dollars on the worksheet. Both computed caps are nonnegative.
    A half dollar is rounded up. -/
def Binding (q : Items) (r : Int) : Prop :=
  ∃ cents, cents ≤ cap q ∧ cents ≤ phase q ∧ (cents = phase q ∨ cents = cap q) ∧
    100*r - 50 ≤ cents ∧ cents < 100*r + 50

def reduction (q : Items) :=
  California.limitation q.filing q.federalAGI q.stateItemsAfterOtherLimits (excluded q)

theorem schedule_ca (q : Items) (r : Int) : reduction q = r ↔ Binding q r := by
  constructor
  · intro h
    refine ⟨min (cap q) (phase q), ?_⟩
    unfold reduction California.limitation California.percent California.nearest California.pos at h
    unfold cap phase
    omega
  · rintro ⟨c, bound⟩
    unfold cap phase at bound
    unfold reduction California.limitation California.percent California.nearest California.pos
    omega

theorem actual_540_input (q : Items) (h : Household) (a : California.ItemInputs)
    (hf : q.filing = h.filing)
    (ht : (q.stateItemsAfterOtherLimits : Int) = (California.itemized h a q.federalAGI).beforeLimit)
    (hp : excluded q = California.pos (h.medicalExpenses - California.portion (California.pos q.federalAGI) 750)
      + a.otherProtectedFederal) :
    (California.itemized h a q.federalAGI).forRegular = q.stateItemsAfterOtherLimits - reduction q := by
  simp only [reduction,hf,ht,hp]
  rfl

def FederalSuspended (start : Date) : Prop :=
  start.year > 2017 ∧ start.year < 2026 ∧ ¬(start.year > 2025)

structure Effect where
  federalReduction : Int
  federalItemized : Int
  stateThreshold : Option Int
  stateReduction : Int
  stateItemized : Int
  deriving Repr, DecidableEq, ToJson

def net (x : Items) (limit : Option Int) (r : Int) : Effect :=
  ⟨0,x.federalItemsAfterOtherLimits,limit,r,x.stateItemsAfterOtherLimits-r⟩

def wrongYear : Outcome Effect := .needs "This question requires a taxable year beginning in 2025."

def run (x : Items) : Outcome Effect :=
  if !x.yearBegins.valid2025 then wrongYear
  else if x.estateOrTrust then .special (net x none 0)
  else .ordinary (net x (some (California.threshold x.filing)) (reduction x))

def Law (x : Items) (y : Outcome Effect) : Prop :=
  (¬x.yearBegins.valid2025 ∧ y = wrongYear) ∨
  (x.yearBegins.valid2025 ∧ FederalSuspended x.yearBegins ∧
    ((x.estateOrTrust ∧ y = .special (net x none 0)) ∨
    (¬x.estateOrTrust ∧ ∃ r, Binding x r ∧ y = .ordinary (net x (some (California.threshold x.filing)) r))))

theorem agrees (x : Items) (y : Outcome Effect) : run x = y ↔ Law x y := by
  have basis : x.yearBegins.valid2025 → FederalSuspended x.yearBegins := by
    simp [Date.valid2025,FederalSuspended]
    omega
  simp only [Law,← schedule_ca,exists_eq_left',run]
  grind

def sample : Items := ⟨⟨2025,1,1⟩,false,.mfj,604411,42000,25000,9000,3000,0,0⟩
def itemizers : Rule := rule Law run agrees sample

theorem different_law_same_agi :
    run sample = .ordinary ⟨0,42000,some 504411,6000,19000⟩ ∧
    run {sample with scheduleAInvestmentInterest := 14000} =
      .ordinary ⟨0,42000,some 504411,1600,23400⟩ := by decide +kernel

end TaxLaw.CheckItemization
