import TaxLaw.Dividends

namespace TaxLaw.Taxable
open SourceReading TaxCode.Individual TaxCode.Forms.ScheduleD Lean

-- §1(j) displaces (a)-(e) tables, (i), (f)(8) and §15 here.
-- For 2025 §1(j)(3),(5) still use 2017 as the index base.
-- Supply the two annual C-CPI-U sums for equal-length August-
-- ending 12-month periods in the required BLS vintage.
def indexed (base quantum newer older : Nat) : Nat :=
  base + (base * (newer - older) / (older * quantum)) * quantum

def initial : Filing → List Nat
  | .single => [9525,38700,82500,157500,200000,500000]
  | .mfs => [9525,38700,82500,157500,200000,300000]
  | .mfj | .qss => [19050,77400,165000,315000,400000,600000]
  | .hoh => [13600,51800,82500,157500,200000,500000]

def capitalStart : Filing → List Nat
  | .single => [38600,425800]
  | .mfs => [38600,239500]
  | .mfj | .qss => [77200,479000]
  | .hoh => [51700,452400]

def recompute (r s : Nat) (f : Option Filing) :=
  let (ordinary,pref,unit) := match f with
    | none => ([2550,9150,12500],[2600,12700],50)
    | some k => (initial k,capitalStart k,if k == Filing.single || k == Filing.mfs then 25 else 50)
  (ordinary.map (fun n => indexed n unit r s)) ++ (pref.map (fun n => indexed n 50 r s))

def official : Option Filing → List Nat
  | none => [3150,11450,15650,3250,15900]
  | some f =>
    let s := C.sched f
    [s.e1,s.e2,s.e3,s.e4,s.e5,s.e6,C.maxZeroRate f,C.max15Rate f].map Int.toNat

-- An inverse consistency witness. Not a representation of the
-- published CPI series. Returns use the published brackets.
theorem common_index (f : Option Filing) : recompute 125274 100000 f = official f := by
  cases f with
  | none => decide +kernel
  | some g => cases g <;> decide +kernel

-- Review §§751/1231(c), §163(d) allocation and original tax
-- character before using the totals. Collectibles here meet §408(m)
-- disregarding (3), held >1 year, amounts actually recognized.
structure ClassAmounts where
  directAndAttributedCollectiblesGains : Nat
  exclusion1202WithoutPercentLimit : Nat
  actualExclusion1202 : Nat
  collectiblesLoss : Nat
  netShortTermLoss : Nat
  longTermCarryIn1212b1B : Nat
  depreciation1250As100PctNotAlreadyOrdinary : Nat
  from1231IncludedInPrevious : Nat
  net1231Gain : Nat

def classes (c : ClassAmounts) : Nat × Nat :=
  let gains := c.directAndAttributedCollectiblesGains +
    (c.exclusion1202WithoutPercentLimit-c.actualExclusion1202)
  let losses := c.collectiblesLoss+c.netShortTermLoss+c.longTermCarryIn1212b1B
  let depr := c.depreciation1250As100PctNotAlreadyOrdinary -
    (c.from1231IncludedInPrevious-c.net1231Gain)
  (gains-losses,depr-(losses-gains))

theorem losses_once (g loss depr : Nat) :
    g-loss+(depr-(loss-g)) = g+depr-loss := by omega

structure Gains where
  taxable : Nat
  qd : Nat
  netCapitalWithoutDividends : Nat
  electedGainAsInvestmentIncome : Nat
  rate28 : Nat
  unrecaptured1250 : Nat
  deriving Repr, ToJson, FromJson

def columns (f : Filing) (g : Gains) : Inputs :=
  ⟨f,g.taxable,g.qd,(g.netCapitalWithoutDividends-g.electedGainAsInvestmentIncome : Nat),
   g.rate28,g.unrecaptured1250⟩

-- Strictly distinguish the graduated cents, the Form 1040 dollar
-- calculation and the alternative literal amount at the 0% rate.
def rateReadings (f : Filing) (g : Gains) :=
  let i := columns f g
  (statuteTax i,Capital.regular i,literalB i-w22 i)

theorem every_schedule (f : Filing) (g : Gains) (h : 0 < ncg (columns f g)) :
    w47 (columns f g) = (rateReadings f g).1 := by
  apply w47_eq_statute <;> simp_all [columns]

-- Estate/trust cents. §1(h)(1)(A)-(F) using the worksheet floor.
def estateCents (ti : Nat) :=
  10*ti + 14*(ti-3150) + 11*(ti-11450) + 2*(ti-15650)

def estateRate (s : Gains) :=
  let t := s.taxable
  let g := s.netCapitalWithoutDividends-s.electedGainAsInvestmentIncome
  let full := g+s.qd
  let adjusted := (g-(s.rate28+s.unrecaptured1250))+s.qd
  let cap := min adjusted t
  let a := max (t-full) (min 11450 (t-adjusted))
  let bottom := min cap ((min t 3250)-(t-adjusted))
  let fifteen := min (cap-bottom) ((min t 15900)-(a+bottom))
  let twenty := cap-bottom-fifteen
  let higher := min g s.unrecaptured1250 - (a+full-t)
  let rest := t-(a+cap+higher)
  min (estateCents t) (estateCents a+15*fifteen+20*twenty+25*higher+28*rest)

set_option maxRecDepth 10000 in
theorem estate_bounds (g : Gains) :
    estateRate g ≤ estateCents g.taxable ∧
    (g.netCapitalWithoutDividends = 0 → g.qd = 0 → estateRate g = estateCents g.taxable) := by
  refine ⟨Nat.min_le_left ..,?_⟩
  intro h q
  have eq : max g.taxable (min 11450 g.taxable) = g.taxable := by omega
  simp [estateRate,h,q,eq]

theorem estate_top (t : Nat) (h : t ≥ 15650) : estateCents t = 377700+37*(t-15650) := by
  unfold estateCents; omega

-- §1(g). Net unearned, taxable and directly connected deductions
-- for each child are before aggregation. Credit, exclusion and
-- deduction limits of the parent stay fixed. Support is measured
-- under §152(c)/(f)(5), ignoring (f)(5)(A).
structure Minor where
  age : Nat
  support : Nat
  student : Bool
  earned911 : Nat
  parentAlive : Bool
  filesJoint : Bool
  taxable : Nat
  agiOtherThanEarned911 : Int
  distributionFromDisabilityTrust652or662 : Nat
  directItemsIfItemizing : Option Nat

def minor (m : Minor) :=
  m.parentAlive && !m.filesJoint && Family.ageSupport m.age m.earned911 m.support m.student

def netUnearned (m : Minor) :=
  if minor m then
    min m.taxable (m.agiOtherThanEarned911.toNat - m.distributionFromDisabilityTrust652or662 -
      1350 - max 1350 (m.directItemsIfItemizing.getD 0)) else 0

structure Parent where
  parentsUnmarried : Bool
  separate : Bool
  firstCustodial152e : Option Bool
  taxableFirst : Nat
  taxableSecond : Nat

inductive Chosen where
  | joint | first | second | checkCustodyOrTie
  deriving DecidableEq

def whose (q : Parent) : Chosen :=
  if q.parentsUnmarried then match q.firstCustodial152e with
    | none => .checkCustodyOrTie | some true => .first | some false => .second
  else if !q.separate then .joint
  else if q.taxableFirst > q.taxableSecond then .first
  else if q.taxableFirst < q.taxableSecond then .second else .checkCustodyOrTie

-- Tax inputs, including any special rate gains, independently
-- computed for parent year ending in child's year barring regs.
structure FamilyTax where
  child : Minor
  qualifyingSiblings : List Minor
  childTax : Nat
  taxOnChildReducedByNet : Nat
  parentAlone : Nat
  parentIncludingEntirePool : Nat

def pooled (p : FamilyTax) := netUnearned p.child + (p.qualifyingSiblings.map netUnearned).sum
def allocation (p : FamilyTax) :=
  if netUnearned p.child = 0 then p.childTax else
    let extra := p.parentIncludingEntirePool-p.parentAlone
    max p.childTax (p.taxOnChildReducedByNet + (extra * netUnearned p.child + pooled p/2)/pooled p)

theorem child_and_parent (p : FamilyTax) : p.childTax ≤ allocation p ∧
    (p.child.filesJoint → netUnearned p.child = 0 ∧ allocation p = p.childTax) := by
  constructor
  · unfold allocation; split
    · exact Nat.le_refl _
    · exact Nat.le_max_left ..
  · intro h; simp [allocation,netUnearned,minor,h]

structure Election where
  child : Minor
  onlyInterestDividendsIncludingAlaska : Bool
  gross : Nat
  estimateInChildNameOr3406 : Bool
  properParentElects : Bool
  interestPreference57a5 : Nat

structure ParentAmounts where
  incomeToParent : Nat
  extraTaxCents : Nat
  preferenceToParent : Nat
  childNoGrossIncomeOr6012Return : Bool
  deriving DecidableEq

def elect (ca : Bool) (s : Election) : Option ParentAmounts :=
  if minor s.child && s.onlyInterestDividendsIncludingAlaska && !s.estimateInChildNameOr3406 &&
    s.properParentElects && 1350 < s.gross && s.gross < 13500 then
    some ⟨s.gross-2700,(if ca then 1 else 10) * min 1350 (s.gross-1350),s.interestPreference57a5,true⟩
  else none

theorem different_parent_rate (s : Election) :
    (elect false s).map ParentAmounts.extraTaxCents =
      (elect true s).map (fun r => 10*r.extraTaxCents) := by
  unfold elect; split <;> simp

inductive AskRate where
  | individual (f : Filing) (g : Gains)
  | fiduciary (g : Gains)
  | character (c : ClassAmounts)
  | dividend (p : Dividend)
  | extraordinary (loss qualified1059c : Nat)
  | child (p : FamilyTax)
  | parent (q : Parent)
  | elective (s : Election)
  | index (f : Option Filing) (newer older : Nat)
  | authorities

inductive Reply where
  | individual (cents worksheetDollars literalExtraZeroDollars : Int)
  | value (amount : Nat)
  | special (gain28 unrecaptured : Nat)
  | taxableMinorAndTINRequired (tax : Nat) (applies : Bool)
  | parent (p : Chosen)
  | election (e : Option ParentAmounts)
  | thresholds (official : List Nat) (recalculated : Option (List Nat))
  | guidance (duties : List String)

def tax2025 : AskRate → Reply
  | .individual f g =>
    let (c,form,excess) := rateReadings f g
    .individual c form excess
  | .fiduciary g => .value (estateRate g)
  | .character c => .special (classes c).1 (classes c).2
  | .dividend p => .value (preferential p)
  | .extraordinary loss q => .value (longLoss loss q)
  | .child p => .taxableMinorAndTINRequired (allocation p) (minor p.child)
  | .parent p => .parent (whose p)
  | .elective s => .election (elect false s)
  | .index f n d => .thresholds (official f) (if d = 0 then none else some (recompute n d f))
  | .authorities => .guidance [
      "Treasury to prescribe indexed next-year tables by Dec 15. j replaces earlier schedules, i and §15. §3402(q)(1) uses fourth lowest single bracket.",
      "Prescribe child regulations. Parent furnishes TIN, child includes it. Child election transfers §57(a)(5).",
      "§1231(c) allocation by forms or regulations. Treasury may regulate and require reporting by RIC, REIT, S, partnership, estate/trust, QEF and on interests.",
      "Apply rules like §751 for attributed collectibles and §904(b)(2)(B) for dividend rate differential."]

def individualRates : Article "US:1" := ⟨direct (fun _ => true) tax2025⟩

end TaxLaw.Taxable
