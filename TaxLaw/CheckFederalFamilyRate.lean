import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalChildIncome

namespace TaxLaw.CheckFederalFamilyRate
open Lean StatutoryCheck

open CheckFederalRateBands (Mix assess ruleH)
open CheckFederalChildIncome
open TaxCode.Individual (Filing)
open California (Date)

-- Under i8615 the comparisons may be between a custodial parent
-- and stepparent, or between never-married parents living together.
structure ParentReturn where
  first : Date
  close : Date
  filing : Filing
  taxable : Nat
  preferred : Mix
  method : Method := .standard
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Relation where
  | marriedSeparate (custodialConsideredUnmarried7703 : Bool)
  | neverMarried (livedTogetherAllYear : Bool)
  | dissolvedOrLegallySeparated
  deriving Repr, ToJson, FromJson

inductive Parents where
  | joint (parents : ParentReturn)
  | oneLiving (parent : ParentReturn)
  | two (pair : Relation) (firstIsCustodial152e : Option Bool) (first second : ParentReturn)
  | unknown
  deriving Repr, ToJson, FromJson

inductive Who where
  | joint | first | second
  deriving Repr, DecidableEq, ToJson, FromJson

def compareIncome : Relation → Bool
  | .marriedSeparate apart => !apart
  | .neverMarried together => together
  | .dissolvedOrLegallySeparated => false

def select : Parents → Option (Who × ParentReturn)
  | .unknown => none
  | .joint p => if p.filing == .mfj then some (.joint,p) else none
  | .oneLiving p => some (.first,p)
  | .two pair custody p q =>
    let first := if !compareIncome pair then custody
      else if p.taxable == q.taxable then none else some (decide (p.taxable > q.taxable))
    first.map (fun a => if a then (.first,p) else (.second,q))

def parentUnderG5 : Parents → Option (Who × ParentReturn)
  | .joint p => if p.filing ≠ .mfj then none else some (.joint,p)
  | .oneLiving p => some (.first,p)
  | .two (.marriedSeparate false) _ p q | .two (.neverMarried true) _ p q =>
      if p.taxable < q.taxable then some (.second,q)
      else if q.taxable < p.taxable then some (.first,p) else none
  | .two _ (some true) p _ => some (.first,p)
  | .two _ (some false) _ q => some (.second,q)
  | _ => none

theorem right_parent (p : Parents) : select p = parentUnderG5 p := by
  cases p with
  | two r c a b =>
    have alternatives : c = none ∨ c = some true ∨ c = some false := by cases c <;> simp
    rcases alternatives with h | h | h <;> rw [h]
    all_goals
      cases r with
      | marriedSeparate k | neverMarried k =>
        cases k <;> simp [select,parentUnderG5,compareIncome]; grind
      | dissolvedOrLegallySeparated => rfl
  | joint => simp [select,parentUnderG5]
  | oneLiving | unknown => rfl

def rightYear (child : Circumstances) (p : ParentReturn) :=
  p.first.valid && p.close.valid && p.first.stamp ≤ p.close.stamp &&
    civilDay p.close-civilDay p.first < 371 &&
    child.first.stamp ≤ p.close.stamp && p.close.stamp ≤ child.close.stamp

structure Family where
  child : Child
  othersUsingSameParent : List Child
  parents : Parents
  deriving Repr, ToJson, FromJson

structure Tax where
  furnishAndIncludeParentTIN : Bool
  attach8615 : Bool
  useParent : Option Who
  netUnearned : Nat
  includingOtherChildren : Nat
  parentalIncreaseDollars : Nat
  allocatedDollars : Nat
  standaloneTaxDollars : Nat
  childTaxDollars : Nat
  deriving Repr, DecidableEq, ToJson

def attach (x : Child) := applies x.facts && x.mustFile6012 && line1 x > 2700

def base (c : Child) := (assess (.individual c.facts.filing false) c.taxable c.preferred).taxFormDollars
def noPool (c : Child) : Tax := ⟨applies c.facts,attach c,none,0,0,0,0,base c,base c⟩

def surcharge (x : Family) (who : Who) (p : ParentReturn) : Tax :=
  let c := x.child
  let n := line5 c
  let kids := c :: x.othersUsingSameParent
  let whole := (kids.map line5).sum
  let parental := fun t mix => (assess (.individual p.filing false) t mix).taxFormDollars
  let old := parental p.taxable p.preferred
  let higher := parental (p.taxable+whole) (add p.preferred (priorPool kids))
  let extra := higher-old
  let bill := (extra*n+whole/2)/whole
  let rest := assess (.individual c.facts.filing false) (c.taxable-n) (after c.preferred (line5Mix c))
  let own := base c
  ⟨true,attach c,some who,n,whole,extra,bill,own,max own (bill+rest.taxFormDollars)⟩

noncomputable def allocatedTax (x : Family) (who : Who) (p : ParentReturn) : Tax :=
  let c := x.child
  let all := c :: x.othersUsingSameParent
  let n := transfer c
  let total := n+(x.othersUsingSameParent.map transfer).sum
  let parent := ruleH (.individual p.filing false)
  let parentPool := parent (p.taxable+total) (add p.preferred (pooledClasses all))
  let extra := parentPool.taxFormDollars-(parent p.taxable p.preferred).taxFormDollars
  let share := (n*extra+total/2)/total
  let rate := ruleH (.individual c.facts.filing false)
  let alone := (rate c.taxable c.preferred).taxFormDollars
  let residual := (rate (c.taxable-n) (after c.preferred (transferredMix c))).taxFormDollars
  ⟨true,attach c,some who,n,total,extra,share,alone,max (residual+share) alone⟩

theorem ordinary_floor_and_share (x : Family) (who : Who) (p : ParentReturn) :
    surcharge x who p = allocatedTax x who p := by
  simp only [surcharge,allocatedTax,base,CheckFederalRateBands.smaller_amount,funext net_unearned,
    allocated_by_class,sum_all_siblings,List.map_cons,List.sum_cons,Nat.mul_comm,Nat.add_comm,Nat.max_comm]

def childEvidence := "Supply child's 2025 facts and the deductible expenses attributable to investments"
def chooseParent := "Identify the proper custodial, joint or higher-taxable-income parent including any remarriage"
def familyEvidence := "Supply the parent tax year ending in this child's tax year and the other children using that parent"
def otherYear := "Apply the tax law of the selected parent's year beginning outside 2025"

def otherMethod := "Recompute this family with the applicable Form 2555, Schedule J or short-year worksheets"

def specialMethod (x : Family) (p : ParentReturn) :=
  p.method != .standard || x.othersUsingSameParent.any (fun k => k.method != .standard && applies k.facts)

def complete (x : Family) (p : ParentReturn) :=
  rightYear x.child.facts p && x.othersUsingSameParent.all (fun k =>
    wellFormed k && (line5 k == 0 || rightYear k.facts p))

def run (x : Family) : Outcome Tax :=
  if x.child.method != .standard then .needs otherMethod
  else if !wellFormed x.child then .needs childEvidence
  else if line5 x.child == 0 then .ordinary (noPool x.child)
  else match select x.parents with
    | none => .needs chooseParent
    | some (w,p) =>
      if specialMethod x p then .needs otherMethod
      else if !complete x p then .needs familyEvidence
      else if !p.first.valid2025 then .needs otherYear
      else .special (surcharge x w p)

def law (x : Family) (y : Outcome Tax) : Prop :=
  if x.child.method ≠ .standard then y = .needs otherMethod else
  (wellFormed x.child = false ∧ y = .needs childEvidence) ∨
  (wellFormed x.child = true ∧
    ((transfer x.child = 0 ∧ y = .ordinary (noPool x.child)) ∨
     (transfer x.child > 0 ∧
      ((parentUnderG5 x.parents = none ∧ y = .needs chooseParent) ∨
        ∃ w p, parentUnderG5 x.parents = some (w,p) ∧
          (if specialMethod x p then y = .needs otherMethod
           else if complete x p then if p.first.valid2025 then y = .special (allocatedTax x w p)
            else y = .needs otherYear else y = .needs familyEvidence)))))

theorem child_due (x : Family) (y : Outcome Tax) : run x = y ↔ law x y := by
  simp only [run,law,← right_parent,← ordinary_floor_and_share,← net_unearned]
  cases select x.parents <;> simp <;> grind

def highIncomeParent : ParentReturn := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,.mfj,800000,{},.standard⟩
def student : Child := ⟨college,5550,16000,6000,10450,0,0,true,{},.standard⟩

theorem three_children :
    run ⟨student,[student,student],.joint highIncomeParent⟩ =
      .special ⟨true,true,some .joint,3300,9900,3663,1221,558,1447⟩ ∧
    run ⟨{student with agiApartFromEarned911 := 2700, agi := 12700,taxable := 2250},[],.unknown⟩ =
      .ordinary ⟨true,false,none,0,0,0,0,226,226⟩ := by decide +kernel

end TaxLaw.CheckFederalFamilyRate
