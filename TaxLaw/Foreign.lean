import TaxLaw.Capital

namespace TaxLaw.Foreign
open Lean TaxCode.Individual TaxCode.Forms.ScheduleD

/-! §911 for already reported cash wages. Tax-home and residence findings,
    validity of the election and attribution of wages to qualifying days
    require evidence. No U.S. government pay, housing or allocable costs. -/
inductive Test where
  | residence (citizenOrTreatyEligibleResident wholeTaxYear : Bool)
  | presence (citizenOrResident : Bool) (fullForeignDaysIn12Months : Nat)
  deriving ToJson, FromJson, Repr

def meets : Test → Bool
  | .residence eligible fullYear => eligible && fullYear
  | .presence eligible days => eligible && 330 ≤ days && days ≤ 366

theorem presence_iff (eligible : Bool) (days : Nat) :
    meets (.presence eligible days) = true ↔ eligible = true ∧ 330 ≤ days ∧ days ≤ 366 := by
  simp [meets, and_assoc]

structure Worker where
  foreignTaxHome : Bool
  test : Test
  /-- Number of days of the qualifying period falling in 2025. -/
  qualifyingDays2025 : Nat
  foreignWagesInPeriod : Nat
  deriving ToJson, FromJson, Repr

def limit (days : Nat) := (130000*days + 182)/365

def wagesExcluded (p : Worker) :=
  if p.foreignTaxHome && meets p.test && p.qualifyingDays2025 ≤ 365 then
    min (limit p.qualifyingDays2025) p.foreignWagesInPeriod else 0

theorem annual_ceiling (p : Worker) :
    wagesExcluded p ≤ 130000 ∧ wagesExcluded p ≤ p.foreignWagesInPeriod := by
  unfold wagesExcluded limit; split <;> simp_all <;> omega

theorem no_tax_home (p : Worker) (h : p.foreignTaxHome = false) : wagesExcluded p = 0 := by
  simp [wagesExcluded, h]

def exclusion (p : Option Worker) (wages : Int) : Except String Nat := do
  let some p := p | return 0
  if !p.foreignTaxHome || !meets p.test || p.qualifyingDays2025 = 0 ||
      p.qualifyingDays2025 > 365 || p.foreignWagesInPeriod = 0 ||
      p.foreignWagesInPeriod > wages then
    throw "Form 2555 tax home, qualification, dates or wage totals need review"
  return wagesExcluded p

/-- No 25/28-percent gain if the foreign earned income worksheet is used.
    Reduce gain first, then qualified dividends by remaining excess. -/
def stacked (excluded : Nat) (i : Inputs) : Inputs :=
  if excluded = 0 then i else
  let excess := max 0 (i.ncg0 + i.qd - i.ti)
  { i with ti := i.ti + excluded, ncg0 := max 0 (i.ncg0 - excess),
           qd := max 0 (i.qd - max 0 (excess-i.ncg0)) }

theorem capital_excess (e : Nat) (i : Inputs) (he : e ≠ 0)
    (hn : 0 ≤ i.ncg0) (hq : 0 ≤ i.qd) (ht : 0 ≤ i.ti) :
    let r := stacked e i
    r.ncg0 + r.qd = min i.ti (i.ncg0 + i.qd) := by
  simp only [stacked, he, ↓reduceIte]; omega

def regular (e : Nat) (i : Inputs) :=
  if e = 0 then Capital.regular i else
    max 0 (Capital.regular (stacked e i) - C.line16Tax i.filing e)

/-- Form 6251 line 7 worksheet. For ordinary capital gain only, trim
    the combined preferential amount *before* stacking the exclusion. -/
def tentative (e : Nat) (te : Int) (reg alt : Inputs) : Int :=
  if e = 0 then roundDollar (Capital.tentativeQ te reg alt) 1600 else
  let r := stacked e reg
  let excluded := 16*(e : Int)
  let pref := min te (16*w10 alt)
  let room0 := 16*max 0 (C.maxZeroRate r.filing - w14 r)
  let room15 := 16*(C.max15Rate r.filing - w21 r) - room0
  let x := te + excluded
  let b := Capital.allocate x pref pref room0 room15
  let t := min (C.rate2628 r.filing x)
    (C.rate2628 r.filing b.ordinary + 15*b.fifteen + 20*b.twenty)
  roundDollar (max 0 (t - C.rate2628 r.filing excluded)) 1600

inductive Category where
  | passive | general | branch
  deriving ToJson, FromJson, Repr, DecidableEq

structure Basket where
  category : Category
  /-- Form 1116 lines 14, 17, 18. Already adjusted for sourcing, eligible
      taxes, deductions, §911, rate differentials, loss accounts and carries. -/
  taxesAvailable : Nat
  netForeign : Int
  worldwide : Nat
  deriving ToJson, FromJson, Repr

inductive Credit where
  | none
  | election904j (allPassive allIncomeAndTaxesOnPayeeStatements : Bool) (creditablePaid : Nat)
  | forms1116 (regular amt : List Basket)
  deriving ToJson, FromJson, Repr

def electable (joint passive statements : Bool) (paid : Nat) : Bool :=
  passive && statements && paid ≤ (if joint then 600 else 300)

theorem election_iff (joint passive shown : Bool) (paid : Nat) :
    electable joint passive shown paid = true ↔
      passive = true ∧ shown = true ∧ paid ≤ (if joint then 600 else 300) := by
  simp [electable, and_assoc]

def basketCredit (tax : Nat) (b : Basket) :=
  let foreign := min b.netForeign.toNat b.worldwide
  let cap := (tax * foreign + b.worldwide/2)/b.worldwide
  min b.taxesAvailable (min tax cap)

theorem tax_and_source_caps (tax : Nat) (b : Basket) :
    basketCredit tax b ≤ tax ∧ basketCredit tax b ≤ b.taxesAvailable ∧
    (b.netForeign ≤ 0 → basketCredit tax b = 0) := by
  unfold basketCredit
  constructor
  · dsimp; omega
  constructor
  · dsimp; omega
  intro h
  have h0 : b.netForeign.toNat = 0 := by omega
  by_cases hD : b.worldwide = 0
  · simp [h0, hD]
  · have small : b.worldwide / 2 < b.worldwide := by omega
    simp [h0, Nat.div_eq_of_lt small]

def credits (tax : Nat) (bs : List Basket) := min tax ((bs.map (basketCredit tax)).sum)

def validBaskets (bs : List Basket) : Bool :=
  let cats := bs.map Basket.category
  !bs.isEmpty && cats.eraseDups.length == cats.length && bs.all (fun b => b.worldwide > 0)

def creditable (k : Credit) (f : Filing) (has2555 : Bool) : Bool :=
  match k with
  | .none => true
  | .election904j passive shown amount => !has2555 && electable (f == .mfj) passive shown amount
  | .forms1116 reg alt =>
    validBaskets reg && validBaskets alt && reg.map Basket.category == alt.map Basket.category

def relief (k : Credit) (regular minimum : Nat) : Nat × Nat :=
  match k with
  | .none => (0, 0)
  | .election904j _ _ paid => (paid, paid)
  | .forms1116 reg alt => (credits regular reg, credits minimum alt)

theorem no_cross_basket (a : List Basket) (b : Basket) (t : Nat) :
    credits t (b::a) ≤ basketCredit t b + credits t a ∧ credits t (b::a) ≤ t := by
  simp only [credits, List.map_cons, List.sum_cons]; omega

theorem election_same_amt (p s : Bool) (paid reg alt : Nat) :
    relief (.election904j p s paid) reg alt = (paid,paid) := by rfl
end TaxLaw.Foreign
