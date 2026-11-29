import TaxLaw.Minimum

namespace TaxLaw.History
open TaxCode.Individual Capital Lean

/-- Federal Schedule D lines 7 and 15 include any balances from before
    2024. Line 1 of the 2025 worksheet retains NEGATIVE taxable income. -/
structure ScheduleD where
  gains : Gains
  beforeFloor : Int
  deriving Repr, ToJson, FromJson

/-- California Schedule D reports a single total, with no rate preference. -/
structure StateD where
  net : Int
  agiLessDeductions : Int
  deriving Repr, ToJson, FromJson

def stateLoss (f : Filing) (x : StateD) : Nat :=
  let loss := (-x.net).toNat
  let line1 := min loss (lossLimit f).toNat
  let line5 := (x.agiLessDeductions + line1).toNat
  loss - min line1 line5

theorem same_when_bases_agree (f : Filing) (g : Gains) (beforeFloor : Int) :
    (stateLoss f ⟨g.short+g.long,beforeFloor⟩ : Int) =
      (g.carry f beforeFloor).short + (g.carry f beforeFloor).long := by
  have h := loss_accounting g f beforeFloor
  have nonneg : 0 ≤ lossLimit f := by unfold lossLimit; split <;> omega
  simp only [Gains.taxed] at h
  unfold stateLoss
  simp only; omega

-- §1212(b)(2) adds the absorbed amount to short-term gains FIRST.
def unabsorbed (g : Gains) : Gains :=
  ⟨max 0 (-g.short - max 0 g.long), max 0 (-g.long - max 0 g.short)⟩

def deductible (corporate separate : Bool) (gains losses : Nat) : Nat :=
  min losses (gains + if corporate then 0 else if separate then 1500 else 3000)

theorem corporation_limit (sep : Bool) (gain loss : Nat) :
    deductible true sep gain loss = min gain loss := by unfold deductible; simp; omega

theorem personal_limit (f : Filing) (gain loss : Nat) :
    (gain : Int) - deductible false (f == .mfs) gain loss =
      (Gains.mk ((gain : Int) - loss) 0).taxed f := by
  by_cases h : f = Filing.mfs <;> simp [deductible, Gains.taxed, lossLimit, h] <;> omega

def absorbed (f : Filing) (g : Gains) (basis : Int) :=
  let loss := max 0 (-g.taxed f)
  min loss (max 0 (basis + loss))

theorem character_order (f : Filing) (g : Gains) (basis : Int) :
    g.carry f basis = unabsorbed ⟨g.short + absorbed f g basis, g.long⟩ := by
  unfold Gains.carry unabsorbed absorbed
  simp only [Gains.mk.injEq]; omega

theorem negative_taxable (f : Filing) (g : Gains) (raw : Int) :
    raw ≤ -lossLimit f → g.carry f raw = unabsorbed g := by
  intro h
  have lim : 0 ≤ lossLimit f := by unfold lossLimit; split <;> omega
  have z : absorbed f g raw = 0 := by simp only [absorbed, Gains.taxed]; omega
  rw [character_order,z,Int.add_zero]

-- IRC §1212(b)(2)(B)(ii) restores §151 deductions to the adjusted
-- income. A smaller basis can only increase the total loss carried.
theorem restoration (f : Filing) (g : Gains) (raw : Int) (deduction151 : Nat) :
    let p := g.carry f raw
    let s := g.carry f (raw + deduction151)
    s.short + s.long ≤ p.short + p.long := by
  have a := loss_accounting g f raw
  have b := loss_accounting g f (raw + deduction151)
  dsimp only at *; omega

structure Schedules where
  federal : ScheduleD
  federalAMT : ScheduleD
  california : StateD
  californiaAMT : StateD
  deriving Repr, ToJson, FromJson

structure Balances where
  federal : Gains := {}
  federalAMT : Gains := {}
  california : Nat := 0
  californiaAMT : Nat := 0
  deriving Repr, DecidableEq, ToJson

def unused (f : Filing) (s : Schedules) : Balances :=
  ⟨s.federal.gains.carry f s.federal.beforeFloor, s.federalAMT.gains.carry f s.federalAMT.beforeFloor,
   stateLoss f s.california, stateLoss f s.californiaAMT⟩

def take (g less : Gains) : Gains := ⟨g.short - less.short, g.long - less.long⟩

def post (s : SalesTotal) (reg alt : Gains) : SalesTotal :=
  {s with regular := take s.regular reg, alternative := take s.alternative alt}

/-- The state uses only the sum. The temporary short column in the
    calculation holds the undivided carry. It is not a holding period. -/
def apply (c : Balances) (us ca : SalesTotal) : SalesTotal × SalesTotal :=
  (post us c.federal c.federalAMT, post ca ⟨c.california,0⟩ ⟨c.californiaAMT,0⟩)

theorem separate_accounts (b : Balances) (us ca : SalesTotal) :
    let r := apply b us ca
    r.1.regular.short + b.federal.short = us.regular.short ∧
    r.1.regular.long + b.federal.long = us.regular.long ∧
    r.1.alternative.short + b.federalAMT.short = us.alternative.short ∧
    r.1.alternative.long + b.federalAMT.long = us.alternative.long ∧
    r.2.regular.short + r.2.regular.long + b.california = ca.regular.short + ca.regular.long ∧
    r.2.alternative.short + r.2.alternative.long + b.californiaAMT = ca.alternative.short + ca.alternative.long := by
  simp only [apply, post, take]; omega

structure Prior where
  year : Nat
  filing : Filing
  sameFilerAndFullYearCalifornia : Bool
  linesConfirmedNoCarryInCurrentGains : Bool
  noSection1256Carryback : Bool
  capital : Option Schedules
  minimum : Option Minimum.Prior
  deriving Repr, ToJson, FromJson

structure Available where
  federal : Minimum.Account
  california : Minimum.Account
  californiaBeforeCorrection : Nat
  deriving Repr, DecidableEq, ToJson

structure Opening where
  losses : Balances
  credits : Option Available
  deriving Repr, DecidableEq, ToJson

def credits (f : Filing) (s : Minimum.Prior) : Available :=
  let ca := Minimum.caFor2025 f s.california
  ⟨Minimum.usFor2025 f s.federal,ca,(ca.beforeFloor - s.california.creditsAgainstPriorAMT).toNat⟩

def supported (f : Filing) (x : Prior) :=
  x.year == 2024 && x.filing == f && x.sameFilerAndFullYearCalifornia &&
  x.linesConfirmedNoCarryInCurrentGains && x.noSection1256Carryback

def checkPrior (f : Filing) (x : Prior) : Except String Opening := do
  if !supported f x then
    throw "Need reviewed 2024 lines, unchanged filer and residence, no duplicated balances or §1256 election"
  if let some a := x.minimum then Minimum.verify f a
  return ⟨(x.capital.map (unused f)).getD {},x.minimum.map (credits f)⟩

theorem verified_only (x : Prior) (f : Filing) (b : Opening) (ok : checkPrior f x = .ok b) :
    x.year = 2024 ∧ x.filing = f ∧ x.sameFilerAndFullYearCalifornia ∧
      x.linesConfirmedNoCarryInCurrentGains ∧ x.noSection1256Carryback := by
  have h : supported f x = true := by
    cases q : supported f x
    · simp [checkPrior, q] at ok
      cases ok
    · rfl
  simpa [supported, and_assoc] using h

structure Closing where
  opening : Opening
  to2026 : Balances
  /-- Show both computations when the §151 restoration matters. -/
  without151IfDifferent? : Option Gains
  federalMTC : Minimum.Credit
  californiaMTC : Minimum.Credit
  deriving Repr, DecidableEq, ToJson
end TaxLaw.History
