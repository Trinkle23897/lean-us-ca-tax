import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalRateBands
import TaxLaw.ChildInvestments

namespace TaxLaw.CheckFederalChildIncome
open Lean StatutoryCheck

open CheckFederalRateBands (Mix)
open TaxCode.Individual (Filing)
open California (Date)

structure Circumstances where
  first : Date
  close : Date
  born : Date
  fullTimeStudentMonths : Nat
  supportDollars : Nat
  earned911 : Nat
  disabilityTrust652or662 : Nat
  parentAliveAtClose : Bool
  filing : Filing
  deriving Repr, ToJson, FromJson

def dates (p : Circumstances) :=
  p.born.valid && p.first.valid2025 && p.close.valid && p.first.stamp ≤ p.close.stamp &&
    p.born.stamp ≤ p.close.stamp && civilDay p.close-civilDay p.first < 371 &&
    p.fullTimeStudentMonths ≤ 12

-- The first day of January birthday rule is included. Support
-- excludes the relevant full-time student's scholarships.
def age (p : Circumstances) :=
  ((California.Statute.tomorrow p.close).stamp-p.born.stamp)/10000

def applies (p : Circumstances) :=
  p.parentAliveAtClose && p.filing != .mfj &&
    Family.ageSupport (age p) (p.earned911+p.disabilityTrust652or662)
      p.supportDollars (p.fullTimeStudentMonths ≥ 5)

def minor (p : Circumstances) : Prop :=
  p.filing ≠ .mfj ∧ p.parentAliveAtClose = true ∧
    (age p ≤ 17 ∨
      (age p < 19 ∨ (p.fullTimeStudentMonths ≥ 5 ∧ age p < 24)) ∧
        p.earned911+p.disabilityTrust652or662 ≤ p.supportDollars/2)

theorem eligibility (p : Circumstances) : applies p = true ↔ minor p := by
  simp [applies,minor,Family.ageSupport]
  grind

inductive Method where
  | standard | foreign2555 | scheduleJ | annualized443
  deriving Repr, DecidableEq, ToJson, FromJson

structure Child where
  facts : Circumstances
  taxable : Nat
  agi : Int
  agiApartFromEarned911 : Int
  standardOrItemized : Nat
  directItemizedUnearned : Nat
  directItemizedQDOrGain : Nat
  mustFile6012 : Bool
  preferred : Mix
  method : Method := .standard
  deriving Repr, ToJson, FromJson

def wellFormed (x : Child) :=
  dates x.facts && x.directItemizedQDOrGain ≤ x.directItemizedUnearned &&
    x.directItemizedUnearned ≤ x.standardOrItemized

def line1 (x : Child) := x.agiApartFromEarned911.toNat-x.facts.disabilityTrust652or662
def line2 (x : Child) := 1350+max 1350 x.directItemizedUnearned
def line3 (x : Child) := line1 x-line2 x
def line5 (x : Child) := if applies x.facts then min (line3 x) x.taxable else 0

noncomputable def transfer (x : Child) := by
  classical
  let limit := 2700+(x.directItemizedUnearned-1350)
  let nonwage := x.agiApartFromEarned911-x.facts.disabilityTrust652or662
  exact if minor x.facts then min x.taxable (nonwage-limit).toNat else 0

theorem net_unearned (x : Child) : line5 x = transfer x := by
  simp only [line1,line2,line3,line5,transfer,← eligibility]
  split <;> omega

-- Whole-dollar reporting with high precision (the existing six
-- decimal-place allocation accepted by the worksheet instructions).
def proportion (n fraction whole : Nat) := ChildRates.part n (min whole fraction) whole

-- 8615 Line 5 worksheets 1, 2 and 3. The third allocation is
-- triggered by the child's lower taxable income.
def deductions (x : Child) : Nat × Nat :=
  let q := x.preferred.qualifiedDividends
  let g := x.preferred.capital
  let n := line1 x
  let fromQD := proportion x.directItemizedQDOrGain q (q+g)
  let fromG := x.directItemizedQDOrGain-fromQD
  if line3 x > x.taxable then
    let mixed := proportion (x.standardOrItemized-x.directItemizedQDOrGain) (q+g) x.agi.toNat
    let qPart := proportion mixed q (q+g)
    (fromQD+qPart,fromG+mixed-qPart)
  else if line2 x > 2700 then
    (fromQD+proportion 1350 q n,fromG+proportion 1350 (min g (n-q)) n)
  else (proportion 2700 q n,proportion 2700 g n)

def prorate (m : Mix) (dividends gain : Nat) : Mix :=
  ⟨gain,dividends,proportion m.collectiblesAnd1202 gain m.capital,
    proportion m.unrecaptured1250 gain m.capital⟩

def line5Mix (x : Child) :=
  let n := line5 x
  let q := min (x.preferred.qualifiedDividends-(deductions x).1) n
  let c := min (x.preferred.capital-(deductions x).2) (n-q)
  prorate x.preferred q c

noncomputable def transferredMix (x : Child) :=
  let n := transfer x
  let remain := n-(x.preferred.qualifiedDividends-(deductions x).1)
  let c := remain-(remain-(x.preferred.capital-(deductions x).2))
  prorate x.preferred (n-remain) c

theorem allocated_by_class (x : Child) : line5Mix x = transferredMix x := by
  simp only [line5Mix,transferredMix,← net_unearned]
  congr 1 <;> omega

def after (m out : Mix) : Mix :=
  ⟨m.capital-out.capital,m.qualifiedDividends-out.qualifiedDividends,
    m.collectiblesAnd1202-out.collectiblesAnd1202,m.unrecaptured1250-out.unrecaptured1250⟩

def add (l r : Mix) : Mix :=
  ⟨l.capital+r.capital,l.qualifiedDividends+r.qualifiedDividends,
    l.collectiblesAnd1202+r.collectiblesAnd1202,l.unrecaptured1250+r.unrecaptured1250⟩

def priorPool (cs : List Child) := cs.foldr (fun x total => add (line5Mix x) total) {}

noncomputable def pooledClasses (cs : List Child) : Mix :=
  let total := fun (f : Mix → Nat) => (cs.map (fun x => f (transferredMix x))).sum
  ⟨total Mix.capital,total Mix.qualifiedDividends,total Mix.collectiblesAnd1202,total Mix.unrecaptured1250⟩

theorem sum_all_siblings (xs : List Child) : priorPool xs = pooledClasses xs := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    change add (line5Mix h) (priorPool xs) = _
    rw [ih,allocated_by_class]
    simp only [add,pooledClasses,List.map_cons,List.sum_cons]

def college : Circumstances :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2003,1,1⟩,5,20000,10000,0,true,.single⟩

theorem january_and_support :
    age college = 23 ∧ applies college = true ∧
    applies {college with born := ⟨2002,1,1⟩} = false ∧
    applies {college with disabilityTrust652or662 := 1} = false ∧
    applies {college with fullTimeStudentMonths := 4} = false := by decide +kernel

end TaxLaw.CheckFederalChildIncome
