import TaxLaw.SortedBy
import TaxLaw.Giving

/-! §170(b),(d). Pub. 526 (2025), Worksheet 2 and Carryovers.
    P.L. 119-21 §§70424–26 do not change the 2025 ordering. Carry
    values are the amounts remaining AFTER any required basis
    revaluation and §170(d)(1)(B) NOL adjustment. -/
namespace TaxLaw.Charity
open Lean

inductive Limit where
  | cash60 | public50 | other30 | capital30 | capital20 | conservation50 | conservation100
  deriving DecidableEq, Repr, ToJson, FromJson

structure Groups where
  cash : Nat := 0
  usual : Nat := 0
  other : Nat := 0
  capital : Nat := 0
  privateGain : Nat := 0
  conservation : Nat := 0
  ranch : Nat := 0
  deriving DecidableEq, Repr, ToJson, FromJson

def Groups.at (g : Groups) : Limit → Nat
  | .cash60 => g.cash
  | .public50 => g.usual
  | .other30 => g.other
  | .capital30 => g.capital
  | .capital20 => g.privateGain
  | .conservation50 => g.conservation
  | .conservation100 => g.ranch

def vector (f : Limit → Nat) : Groups :=
  ⟨f .cash60,f .public50,f .other30,f .capital30,f .capital20,
   f .conservation50,f .conservation100⟩

private theorem fromFn (f : Limit → Nat) (k : Limit) :
    (vector f).at k = f k := by cases k <;> rfl

def add (a b : Groups) := vector (fun k => a.at k + b.at k)
def difference (a b : Groups) := vector (fun k => a.at k - b.at k)
def use (a b : Groups) := vector (fun k => min (a.at k) (b.at k))
def amount (g : Groups) := g.cash+g.usual+g.other+g.capital+g.privateGain+g.conservation+g.ranch

def pct (base tenths : Nat) := (tenths*base+5)/10

/-- Match the 2025 Worksheet. Line 20 includes the REQUESTED
    amount on line 8, not just the amount allowed on line 30. -/
def worksheet (base : Nat) (x : Groups) : Groups :=
  let half := pct base 5
  let t := pct base 3
  let cash := min x.cash (pct base 6)
  let ordinary := min x.usual (half-cash)
  let other := min x.other (min t (half-x.cash-x.usual-x.capital))
  let cap := min x.capital (min t (half-x.cash-x.usual))
  let prv := min x.privateGain (min (pct base 2)
    (min (min (t-other) (t-cap)) (half-cash-ordinary-other-cap)))
  let main := cash+ordinary+other+cap+prv
  let q := min x.conservation (half-main)
  ⟨cash,ordinary,other,cap,prv,q,min x.ranch (base-main-q)⟩

theorem category_cap (b : Nat) (g : Groups) (k : Limit) :
    (worksheet b g).at k ≤ g.at k := by
  cases k <;> exact Nat.min_le_left _ _

theorem private_priority (b : Nat) (g : Groups) :
    let y := worksheet b g
    y.other+y.privateGain ≤ pct b 3 ∧ y.capital+y.privateGain ≤ pct b 3 ∧
      (pct b 5 ≤ g.cash+g.usual+g.capital → y.other = 0) := by
  let y := worksheet b g
  have a : y.other ≤ pct b 3 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have c : y.capital ≤ pct b 3 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have p : y.privateGain ≤ min (pct b 3 - y.other) (pct b 3 - y.capital) :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
  have room : y.other ≤ pct b 5 - g.cash - g.usual - g.capital :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  change y.other+y.privateGain ≤ _ ∧ y.capital+y.privateGain ≤ _ ∧ (_ → y.other = 0)
  omega

theorem aggregate_bound (b : Nat) (g : Groups) :
    let y := worksheet b g
    amount y ≤ b ∧ (g.ranch = 0 → amount y ≤ max (pct b 5) y.cash) := by
  have f : pct b 5 ≤ b ∧ pct b 6 ≤ b := by unfold pct; omega
  let h := pct b 5
  let y := worksheet b g
  have cash : y.cash ≤ pct b 6 := Nat.min_le_right _ _
  have usual : y.usual ≤ h-y.cash := Nat.min_le_right _ _
  have cap : y.capital ≤ h-g.cash-g.usual :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have other : y.other ≤ h-g.cash-g.usual-g.capital :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have p : y.privateGain ≤ h-y.cash-y.usual-y.other-y.capital :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
  let ordinary := y.cash+y.usual+y.other+y.capital+y.privateGain
  have cons : y.conservation ≤ h-ordinary := Nat.min_le_right _ _
  have farm : y.ranch ≤ b-ordinary-y.conservation := Nat.min_le_right _ _
  have a : y.cash ≤ g.cash := category_cap b g .cash60
  have d : y.usual ≤ g.usual := category_cap b g .public50
  have e : y.capital ≤ g.capital := category_cap b g .capital30
  have g0 : y.ranch ≤ g.ranch := category_cap b g .conservation100
  change ordinary+y.conservation+y.ranch ≤ b ∧
    (g.ranch = 0 → ordinary+y.conservation+y.ranch ≤ max h y.cash)
  have upper : ordinary ≤ max h y.cash := by
    unfold ordinary
    omega
  change h ≤ b ∧ _ at f
  omega

def horizon : Limit → Nat
  | .conservation50 | .conservation100 => 15
  | _ => 5

structure Vintage where
  year : Nat
  balance : Groups
  deriving DecidableEq, Repr, ToJson, FromJson

structure Consumption where
  year : Nat
  used : Groups
  next : Groups
  expires : Groups
  deriving DecidableEq, Repr, ToJson

def eligible (v : Vintage) :=
  vector (fun k => if v.year ≤ 2025 ∧ 2025 ≤ v.year+horizon k then v.balance.at k else 0)

def assign (v : Vintage) (allowance : Groups) : Consumption :=
  let take := use (eligible v) allowance
  let rest := difference v.balance take
  let later := vector (fun k => if 2025 < v.year+horizon k then rest.at k else 0)
  ⟨v.year,take,later,difference rest later⟩

theorem vintage_partition (v : Vintage) (left : Groups) (k : Limit) :
    let e := assign v left
    e.used.at k + e.next.at k + e.expires.at k = v.balance.at k ∧
    (v.year + horizon k ≤ 2025 → e.next.at k = 0) ∧
    (v.year + horizon k < 2025 → e.used.at k = 0) := by
  simp only [assign,eligible,difference,use,fromFn]
  split <;> split <;> omega

def pool : List Vintage → Groups
  | [] => {}
  | a::v => add (eligible a) (pool v)

def allocate (room : Groups) : List Vintage → List Consumption
  | [] => []
  | v::xs =>
    let r := assign v room
    r :: allocate (difference room r.used) xs

theorem allocated_exactly (room : Groups) (v : List Vintage) (k : Limit) :
    ((allocate room v).map (fun x => x.used.at k)).sum =
      min (room.at k) ((pool v).at k) := by
  induction v generalizing room with
  | nil => cases k <;> simp [pool,Groups.at,allocate]
  | cons a vs ih =>
    simp only [allocate,pool,List.map_cons,List.sum_cons,ih,assign,use,difference,add,fromFn]
    omega

def adjustedBasisCarry (fmv basis alreadyUsed : Nat) := min fmv basis-alreadyUsed

theorem reelection (a b used : Nat) :
    adjustedBasisCarry a b used ≤ a-used ∧ adjustedBasisCarry a b used ≤ b-used := by
  unfold adjustedBasisCarry; omega

def stateClasses (g : Groups) : Bool :=
  g.cash == 0 && g.conservation == 0 && g.ranch == 0

def validPrior (ca : Bool) (x : List Vintage) :=
  (x.map Vintage.year).eraseDups.length == x.length &&
    x.all (fun v => 2010 ≤ v.year && v.year < 2025 && (!ca || stateClasses v.balance))

structure Annual where
  claim : Groups
  deductible : Groups
  beforeItemization : Nat
  ledger : List Consumption
  deriving DecidableEq, Repr, ToJson

-- At most fifteen carry vintages. Structural recursion also permits
-- direct kernel reduction of complete multi-year sample answers.
def insertYear := SortedBy.insert Vintage.year
def oldest := SortedBy.oldest Vintage.year

theorem chronological (prior : List Vintage) :
    prior.Perm (oldest prior) ∧ (oldest prior).Pairwise (fun x y => x.year ≤ y.year) :=
  SortedBy.chronological Vintage.year prior

def settle (base : Nat) (current : Groups) (prior : List Vintage) : Annual :=
  let order := Vintage.mk 2025 current :: oldest prior
  let requested := pool order
  let limit := worksheet base requested
  ⟨requested,limit,amount limit,allocate limit order⟩

theorem priority_accounted (base : Nat) (g : Groups) (vs : List Vintage) (k : Limit) :
    let result := settle base g vs
    (result.ledger.map (fun x => x.used.at k)).sum = result.deductible.at k := by
  simp only [settle,allocated_exactly,Nat.min_eq_left (category_cap _ _ _)]

theorem irs_priority :
    (settle 20000 {cash := 9500} [⟨2024,{cash := 1000}⟩]).beforeItemization = 10500 ∧
    let y := settle 24000 {cash := 6000,other := 3000} [⟨2024,{capital := 5000}⟩]
    y.deductible.other = 1000 ∧ y.deductible.capital = 5000 ∧ y.beforeItemization = 12000 := by
  decide +kernel

end TaxLaw.Charity
