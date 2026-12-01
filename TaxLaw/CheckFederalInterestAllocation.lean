import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalInterestLimit

namespace TaxLaw.CheckFederalInterestAllocation
open Lean StatutoryCheck

open CheckFederalEnergyCosts (Money cash cents)

-- §1.163(j)-6(f)(2). Inputs are the allocable items from step 2
-- (exclude partner basis, investment and remedial items). Fractions
-- remain exact throughout all eleven steps.
structure Partner where
  ati : Int
  interestIncome : Nat
  expenseExcludingFloor : Nat
  floor : Nat
  deriving Repr, ToJson, FromJson

def remainder (mine total claims : Rat) : Rat :=
  if total = 0 then max 0 mine else max 0 ((total-claims)*mine/total)

def adjusted (mine total claims : Rat) := max 0 (mine-claims*(mine/total))

theorem reduction_never_negative (x y z : Rat) :
    remainder x y z = adjusted x y z ∧ 0 ≤ remainder x y z := by
  unfold remainder adjusted
  split <;> grind

abbrev MatchItems := Rat → Rat → Rat → Rat

def total {A : Type} (ps : List A) (f : A → Rat) := (ps.map f).sum

def positive (p : Partner) := cents p.ati.toNat
def negative (p : Partner) := cents (-p.ati).toNat
def surplus (p : Partner) := cents (p.interestIncome-p.expenseExcludingFloor)
def shortfall (p : Partner) := cents (p.expenseExcludingFloor-p.interestIncome)

structure Matched where
  person : Partner
  excessIncome : Rat
  excessCapacity : Rat
  deficientCapacity : Rat
  priority : Rat

def stepSeven (allocate : MatchItems) (ps : List Partner) : List Matched :=
  let i := total ps surplus
  let j := total ps shortfall
  let pos := total ps positive
  let neg := total ps negative
  ps.map fun p =>
    let excessIncome := allocate (surplus p) i j
    let expense := allocate (shortfall p) j i
    let capacity := 3*allocate (positive p) pos neg/10
    let deficit := max 0 (expense-capacity)
    ⟨p,excessIncome,max 0 (capacity-expense),deficit,
      if deficit = 0 then 0 else 3*positive p/10-capacity⟩

def usable (q : Matched) := min q.priority q.deficientCapacity

-- When total usable priority exceeds the surplus, step 8(D)
-- completely excludes nonpriority deficits from the second matching.
def priorityNet (priorityShare : Rat) (q : Matched) : Rat :=
  if q.priority = 0 then 0 else priorityShare*q.priority - q.deficientCapacity

structure Entry where
  deductibleIncludingFloor : Money
  eti : Money
  ebie : Money
  ebii : Money
  deriving Repr, DecidableEq, ToJson

def allocation (q : Matched) (eti ebie : Rat) : Entry :=
  ⟨cash (cents (q.person.expenseExcludingFloor+q.person.floor)-ebie),
    cash eti,cash ebie,cash q.excessIncome⟩

def eleven (allocate : MatchItems) (ps : List Partner) : List Entry :=
  let xs := stepSeven allocate ps
  let extra := total xs Matched.excessCapacity
  let missing := total xs Matched.deficientCapacity
  if total ps negative = 0 ∨ missing ≤ extra ∨ extra = 0 then
    xs.map fun q => allocation q (allocate q.excessCapacity extra missing * 10/3)
      (allocate q.deficientCapacity missing extra)
  else
    let right := total xs usable
    if right ≤ extra then
      xs.map fun q => allocation q 0
        (allocate (q.deficientCapacity-usable q) (missing-right) (extra-right))
    else
      let share := extra / total xs Matched.priority
      let deficit := fun q => max 0 (-priorityNet share q)
      let left := total xs (fun q => max 0 (priorityNet share q))
      let due := total xs deficit
      xs.map fun q => allocation q 0
        (if q.priority = 0 then q.deficientCapacity else allocate (deficit q) due left)

theorem each_distribution (ps : List Partner) : eleven remainder ps = eleven adjusted ps := by
  have h : remainder = adjusted := funext fun x => funext fun y => funext fun z =>
    (reduction_never_negative x y z).1
  rw [h]

-- §1.163(j)-6(f)(1)(iii) uses percentages of corresponding 704(b)
-- items for a publicly traded partnership. A single common set of
-- percentages also covers pro-rata S-corporation distributions.
structure Weight where
  expense : Nat
  taxable : Nat
  income : Nat
  deriving Repr, ToJson, FromJson

def splitBy (amount : Rat) (weights : List Weight) (get : Weight → Nat) (w : Weight) :=
  if amount = 0 then 0 else amount*cents (get w) / cents ((weights.map get).sum)

def proRata (s : CheckFederalInterestLimit.Sheet) (ws : List Weight) (w : Weight) : Entry :=
  let m := s.excessTaxableIncome
  let eti := (m.centsNumerator : Rat)/cents m.denominator
  ⟨cash (splitBy (cents s.permittedTenths/10) ws Weight.expense w),
    cash (splitBy eti ws Weight.taxable w),
    cash (splitBy (cents s.partnershipExcessInterestExpenseTenths/10) ws Weight.expense w),
    cash (splitBy (cents s.excessInterestIncomeCents) ws Weight.income w)⟩

-- Weights distribute an actual item. An entity can have no
-- expense, excess taxable income, or excess interest income to split.
def sufficient (ws : List Weight) (v : CheckFederalInterestLimit.Sheet) :=
  !ws.isEmpty &&
  (v.permittedTenths + v.partnershipExcessInterestExpenseTenths == 0 || (ws.map Weight.expense).sum > 0) &&
  (v.excessTaxableIncome.centsNumerator == 0 || (ws.map Weight.taxable).sum > 0) &&
  (v.excessInterestIncomeCents == 0 || (ws.map Weight.income).sum > 0)

theorem positive_item_needs_its_weights (ws : List Weight) (v : CheckFederalInterestLimit.Sheet) :
    sufficient ws v = true ↔ ws ≠ [] ∧
      ((ws.map Weight.expense).sum = 0 → v.permittedTenths = 0 ∧ v.partnershipExcessInterestExpenseTenths = 0) ∧
      ((ws.map Weight.taxable).sum = 0 → v.excessTaxableIncome.centsNumerator = 0) ∧
      ((ws.map Weight.income).sum = 0 → v.excessInterestIncomeCents = 0) := by
  simp [sufficient]
  grind

def checked (r : CheckFederalInterestLimit.Result) (ps : List Partner) :=
  let t := r.nonExcepted
  let floor := (ps.map Partner.floor).sum
  let interest := (ps.map Partner.interestIncome).sum
  let expense := floor+(ps.map Partner.expenseExcludingFloor).sum
  !ps.isEmpty && t.tentativeAdjustedCents == (ps.map Partner.ati).sum &&
    t.limitTenths == some (3*t.tentativeAdjustedCents.toNat+10*(interest+floor)) &&
    t.permittedTenths+t.partnershipExcessInterestExpenseTenths == 10*expense &&
    floor == r.accounts.floorInterestCents

inductive Owners where
  | partnership (rows : List Partner)
  | publiclyTraded (weights : List Weight)
  | sCorporation (shares : List Nat)
  deriving Repr, ToJson, FromJson

def mode : Owners → Interest.Entity
  | .partnership _ | .publiclyTraded _ => .partnership
  | .sCorporation _ => .s

def check := "核对合伙分配收入、费用及调整后应税收入与本级汇总。上市合伙须用对应 §704(b) 份额。"

def entries (algorithm : MatchItems) (allocations : Owners)
    (r : CheckFederalInterestLimit.Result) : Outcome (List Entry) :=
  match allocations with
  | .partnership ps =>
    if checked r ps then .ordinary (eleven algorithm ps) else .needs check
  | .publiclyTraded ws =>
    if sufficient ws r.nonExcepted then .special (ws.map (proRata r.nonExcepted ws))
    else .needs check
  | .sCorporation shares =>
    let ws : List Weight := shares.map (fun n => ⟨n,n,n⟩)
    if shares.sum > 0 then .special (ws.map (proRata r.nonExcepted ws)) else .needs check

-- An exempt entity has no §163(j) excess items to distribute.
def answer (f : Interest.Entity) (a : Owners) (g : MatchItems) :
    Outcome CheckFederalInterestLimit.Result → Outcome (List Entry)
  | .ordinary r => if f == mode a then entries g a r else .outside
  | .needs q => .needs q
  | _ => .outside

def run (x : CheckFederalInterestLimit.Year) (a : Owners) :=
  answer x.filer a remainder (CheckFederalInterestLimit.run x)

def law (x : CheckFederalInterestLimit.Year) (a : Owners) (y : Outcome (List Entry)) :=
  ∃ v, CheckFederalInterestLimit.law x v ∧ y = answer x.filer a adjusted v

theorem agrees (x : CheckFederalInterestLimit.Year) (a : Owners) (y : Outcome (List Entry)) :
    run x a = y ↔ law x a y := by
  simp only [run,law,← CheckFederalInterestLimit.agrees,exists_eq_left']
  cases CheckFederalInterestLimit.run x <;> cases a <;> simp only [answer,entries,each_distribution] <;>
    exact eq_comm
-- Treasury Reg. §1.163(j)-6(o)(20), in cents. Negative allocable
-- income triggers the priority right. D's deficit cannot benefit
-- from the priority pool of B and C.
def four : Owners :=
  .partnership [⟨10000,0,0,0⟩,⟨10000,0,4000,0⟩,⟨40000,0,6000,0⟩,⟨-40000,0,4000,0⟩]

def partnerYear : CheckFederalInterestLimit.Year :=
  ⟨.partnership,⟨true,none⟩,[⟨.regular,14000,0,0,[]⟩],
    0,6000,0,0,0,0,0,0,[],0,0⟩

def share (used suspended : Nat) : Entry := ⟨⟨used,1⟩,⟨0,1⟩,⟨suspended,1⟩,⟨0,1⟩⟩

theorem ptp_without_interest_income :
    run partnerYear (.publiclyTraded [⟨1,1,0⟩,⟨1,1,0⟩]) =
      .special [share 3000 4000,share 3000 4000] ∧
    run partnerYear (.publiclyTraded [⟨0,1,0⟩,⟨0,1,0⟩]) = .needs check := by decide +kernel

set_option maxRecDepth 20000 in
theorem treasury_example_twenty :
    run partnerYear four =
      .ordinary [share 0 0,share 1200 2800, share 4800 1200,share 0 4000] ∧
    run {partnerYear with tentative6 := 6001} four = .needs check ∧
    run {partnerYear with filer := .s} (.sCorporation [1,1]) =
      .special [share 3000 0,share 3000 0] := by decide +kernel

end TaxLaw.CheckFederalInterestAllocation
