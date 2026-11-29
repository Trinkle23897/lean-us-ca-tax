import TaxLaw.History

/-! §1212. Years are relative taxable years, not assumed to be 365 days.
    Capacities refer to capital gain net income before this loss and later
    losses (with the special RIC exception); NOL room is determined separately. -/
namespace TaxLaw.Periods
open Lean TaxCode.Individual Capital

structure Window (α : Type) where
  thirdPrior : α
  secondPrior : α
  previous : α
  deriving Repr, ToJson, FromJson, DecidableEq

def Window.map (f : α → β) (w : Window α) : Window β :=
  ⟨f w.thirdPrior, f w.secondPrior, f w.previous⟩

def Window.sum (w : Window Nat) := w.thirdPrior + w.secondPrior + w.previous

def absorb (w : Window Nat) (loss : Nat) : Window Nat :=
  let a := min w.thirdPrior loss
  let b := min w.secondPrior (loss - a)
  ⟨a,b,min w.previous (loss - a - b)⟩

theorem earliest (w : Window Nat) (loss : Nat) :
    let a := absorb w loss
    a.thirdPrior ≤ w.thirdPrior ∧ a.secondPrior ≤ w.secondPrior ∧ a.previous ≤ w.previous ∧
    (a.secondPrior > 0 → a.thirdPrior = w.thirdPrior) ∧
    (a.previous > 0 → a.thirdPrior = w.thirdPrior ∧ a.secondPrior = w.secondPrior) ∧
    a.sum = min loss w.sum := by simp only [absorb,Window.sum]; omega

inductive CompanyKind where
  | ordinary | ric | reit
  deriving Repr, DecidableEq, ToJson, FromJson

structure Receives where
  kind : CompanyKind
  gainBeforeLossAndLater : Nat
  roomBeforeNOL : Nat
  deriving Repr, ToJson, FromJson

def backRoom (ca : Bool) (y : Receives) :=
  if ca || y.kind != .ordinary then 0 else min y.gainBeforeLossAndLater y.roomBeforeNOL

-- §1212(a)(2). A subdivision or instrumentality of a foreign government
-- counts. Include worthless securities treated as sold under §165(g)(1).
structure Taken where
  foreignGovernmentOrInstrumentality : Bool
  byTaking : Bool
  directLossIncluded : Nat
  worthlessSecuritiesLoss165g1Included : Nat
  deriving Repr, ToJson, FromJson

def expropriated (x : Taken) :=
  if x.foreignGovernmentOrInstrumentality && x.byTaking then
    x.directLossIncluded + x.worthlessSecuritiesLoss165g1Included else 0

structure Tranches where
  ordinary : Nat
  foreign : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

structure Schedule where
  shortLossBack : Window Nat
  forwardShort : Tranches
  deriving Repr, DecidableEq, ToJson

def scheduled (ca : Bool) (w : Window Receives) (loss ex : Nat) : Schedule :=
  let foreign := min loss ex
  let rest := loss - foreign
  let back := absorb (w.map (backRoom ca)) rest
  ⟨back,⟨rest - back.sum,foreign⟩⟩

theorem corporate_conservation (ca : Bool) (w : Window Receives) (l e : Nat) :
    let s := scheduled ca w l e
    s.shortLossBack.sum + s.forwardShort.ordinary + s.forwardShort.foreign = l ∧
    s.forwardShort.foreign = min l e := by
  have h := (earliest (w.map (backRoom ca)) (l - min l e)).2.2.2.2.2
  have lim := Nat.min_le_left l e
  have applied := Nat.min_le_left (l - min l e) (w.map (backRoom ca)).sum
  simp only [scheduled, h, and_true]
  rw [Nat.add_sub_of_le applied, Nat.sub_add_cancel lim]

theorem state_bar (w : Window Receives) (l e : Nat) :
    (scheduled true w l e).shortLossBack.sum = 0 := by
  simp [scheduled,Window.map,backRoom,absorb,Window.sum]

theorem restricted_back (y : Receives) :
    backRoom false y ≤ y.roomBeforeNOL ∧
    (y.kind = .ric ∨ y.kind = .reit → backRoom false y = 0) := by
  unfold backRoom; cases y.kind <;> simp; omega

structure Next where
  applied : Tranches
  remaining : Tranches
  expired : Tranches
  deriving Repr, DecidableEq, ToJson

-- Apply the ordinary portion before the expropriation loss. Expiration
-- here means not usable in the FOLLOWING taxable year.
def advance (age : Nat) (t : Tranches) (gain : Nat) : Next :=
  let a := if 0 < age ∧ age ≤ 5 then min gain t.ordinary else 0
  let b := if 0 < age ∧ age ≤ 10 then min (gain - a) t.foreign else 0
  let c := if age < 5 then t.ordinary - a else 0
  let d := if age < 10 then t.foreign - b else 0
  ⟨⟨a,b⟩,⟨c,d⟩,⟨t.ordinary-a-c,t.foreign-b-d⟩⟩

theorem forward_priority (t : Tranches) (age gain : Nat) :
    let s := advance age t gain
    s.applied.ordinary + s.applied.foreign ≤ gain ∧
    (age ≤ 5 → s.applied.foreign > 0 → s.applied.ordinary = t.ordinary) ∧
    s.applied.ordinary + s.remaining.ordinary + s.expired.ordinary = t.ordinary ∧
    s.applied.foreign + s.remaining.foreign + s.expired.foreign = t.foreign := by
  simp only [advance]; grind

theorem expiry (age : Nat) (t : Tranches) (gain : Nat) :
    let s := advance age t gain
    (5 < age → s.applied.ordinary = 0) ∧ (10 < age → s.applied.foreign = 0) ∧
    (5 ≤ age → s.remaining.ordinary = 0) ∧ (10 ≤ age → s.remaining.foreign = 0) := by
  simp only [advance]; grind

-- A prior §1212(a)(1) short-term loss does not generate a fresh
-- RIC loss. RIC losses that arise later still reduce gain capacity.
def ricCapacity (normal laterRicNetLoss : Nat) := normal - laterRicNetLoss

def ricFirstDay (incl : Gains) (ordinaryLossIncluded : Nat) : Gains :=
  History.unabsorbed ⟨incl.short+ordinaryLossIncluded,incl.long⟩

theorem no_ric_recycling (g : Gains) (old : Nat) :
    ricFirstDay ⟨g.short-old,g.long⟩ old = History.unabsorbed g := by
  unfold ricFirstDay
  simp

/-- Successive capacities are supplied from earliest to latest.
    At a RIC target the adjusted capacity must include §1212(a)(3)(A) losses. -/
structure Future where
  gainBeforeThisAndLater : Nat
  ricLaterLoss : Option Nat
  deriving Repr, ToJson, FromJson

def forward (age : Nat) (t : Tranches) : List Future → List Next
  | [] => []
  | y::ys =>
    let n := advance age t (ricCapacity y.gainBeforeThisAndLater (y.ricLaterLoss.getD 0))
    n :: forward (age+1) n.remaining ys

theorem consecutive (age : Nat) (t : Tranches) (ys : List Future) :
    (forward age t ys).length = ys.length := by
  induction ys generalizing age t <;> simp_all [forward]

structure CompanyLoss where
  kind : CompanyKind
  gainsIncludingOrdinaryCarry : Gains
  included1212a1 : Nat
  foreignLosses : List Taken
  earlier : Window Receives
  later : List Future
  deriving Repr, ToJson, FromJson

def ownLoss (x : CompanyLoss) :=
  (-(x.gainsIncludingOrdinaryCarry.short+x.gainsIncludingOrdinaryCarry.long+x.included1212a1)).toNat

inductive CompanyEffect where
  | none
  | firstDay (character : Gains)
  | carryYears (opening : Schedule) (subsequent : List Next)
  deriving Repr, DecidableEq, ToJson

def standardCompany (ca : Bool) (x : CompanyLoss) :=
  let s := scheduled ca x.earlier (ownLoss x) (x.foreignLosses.map expropriated).sum
  CompanyEffect.carryYears s (forward 1 s.forwardShort x.later)

def company (ca : Bool) (x : CompanyLoss) :=
  if ownLoss x = 0 then CompanyEffect.none
  else if x.kind = .ric then .firstDay (ricFirstDay x.gainsIncludingOrdinaryCarry x.included1212a1)
  else standardCompany ca x

-- §1212(c) applies to individuals, not corporations, estates or trusts.
-- Output for 40% and 60% allocations is measured in FIFTHS of a dollar.
structure ContractYear where
  gain1256 : Nat
  totalGainNet : Nat
  roomBeforeNOL : Nat
  deriving Repr, ToJson, FromJson

def contractRoom (y : ContractYear) := min (min y.gain1256 y.totalGainNet) y.roomBeforeNOL

structure PersonLoss where
  filing : Filing
  g : Gains
  incomeBeforeFloor : Int
  deduction151OrInLieu : Nat
  estateOrTrust : Bool
  elected : Bool
  contractNet : Int  -- only contracts defined by and subject to §1256
  earlier : Window ContractYear
  deriving Repr, ToJson, FromJson

def PersonLoss.basis (x : PersonLoss) := x.incomeBeforeFloor + x.deduction151OrInLieu
def nextYear (x : PersonLoss) := x.g.carry x.filing x.basis

def limitBack (x : PersonLoss) :=
  let loss1256 := (-x.contractNet - lossLimit x.filing).toNat
  min loss1256 ((nextYear x).short + (nextYear x).long).toNat

def backAllowed (ca : Bool) (x : PersonLoss) :=
  !ca && !x.estateOrTrust && x.elected && 0 < limitBack x

def fractions (n : Nat) : Gains := ⟨2*n,3*n⟩

theorem proportions (n : Nat) :
    (fractions n).short + (fractions n).long = 5*n ∧
    3*(fractions n).short = 2*(fractions n).long := by simp only [fractions]; omega

structure PersonEffect where
  backDollars : Window Nat
  backFifths : Window Gains
  nextFifths : Gains
  deriving Repr, DecidableEq, ToJson

def afterCarryback (x : PersonLoss) (back : Window Nat) : PersonEffect :=
  let g := fractions back.sum
  let k := History.absorbed x.filing x.g x.basis
  let next := History.unabsorbed ⟨5*(x.g.short+k)+g.short,5*x.g.long+g.long⟩
  ⟨back,back.map fractions,next⟩

def elected (x : PersonLoss) :=
  afterCarryback x (absorb (x.earlier.map contractRoom) (limitBack x))

def person (ca : Bool) (x : PersonLoss) :=
  if backAllowed ca x then elected x else afterCarryback x ⟨0,0,0⟩

def remainsContractLoss (amount : Nat) (fromContracts : Bool) :=
  if fromContracts then amount else 0

theorem tagged (amount : Nat) (fromContracts : Bool) :
    0 < remainsContractLoss amount fromContracts ↔ fromContracts = true ∧ 0 < amount := by
  cases fromContracts <;> simp [remainsContractLoss]

theorem barred (ca : Bool) (x : PersonLoss) (prohibition : ca ∨ x.estateOrTrust ∨ x.elected = false) :
    (person ca x).backDollars.sum = 0 := by
  rcases prohibition with h|h|h <;> simp [person,backAllowed,h,afterCarryback,Window.sum]

theorem no_duplicate_loss (ca : Bool) (x : PersonLoss) :
    let a := person ca x
    5 * (a.backDollars.sum : Int) + a.nextFifths.short + a.nextFifths.long =
      5 * ((nextYear x).short + (nextYear x).long) := by
  have n := History.character_order x.filing x.g x.basis
  change nextYear x = _ at n
  have k := (earliest (x.earlier.map contractRoom) (limitBack x)).2.2.2.2.2
  have room : limitBack x ≤ ((nextYear x).short + (nextYear x).long).toNat := by
    unfold limitBack; exact Nat.min_le_right _ _
  unfold person
  split <;> simp only [elected,afterCarryback,fractions,n,Window.sum,History.unabsorbed] at * <;> omega

end TaxLaw.Periods
