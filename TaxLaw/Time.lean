import TaxLaw.Evidence
import California.Year

namespace TaxLaw.Time
open California (Date)

/-! The temporal test of a specified amendment or local clause. Satisfying
    it is never a decision on the rest of the section. Calendar-year
    estimates are inappropriate for fiscal years. -/
inductive Event where
  | yearStart | yearEnd | stock | deathGift | service | contribution
  | plan | payment | fuel | bond | remuneration | distribution | sale
  | gain | acquisition | paidIncurred | transfer | death | transaction
  deriving DecidableEq, Repr, Lean.ToJson

def Event.phrase : Event → String
  | .yearStart => "taxable years beginning"
  | .yearEnd => "taxable years ending"
  | .stock => "stock issued"
  | .deathGift => "estates of decedents dying and gifts made"
  | .service => "property placed in service"
  | .contribution => "contributions made"
  | .plan => "plan years beginning"
  | .payment => "payments made"
  | .fuel => "fuel sold or used"
  | .bond => "bonds issued"
  | .remuneration => "remuneration paid"
  | .distribution => "distributions made"
  | .sale => "sales"
  | .gain => "gains recognized"
  | .acquisition => "property acquired"
  | .paidIncurred => "amounts paid or incurred"
  | .transfer => "transfers made"
  | .death => "estates of decedents dying"
  | .transaction => "transactions"

inductive Side where
  | after | from | before | through
  deriving DecidableEq, Repr, Lean.ToJson

def Side.phrase : Side → String
  | .after => "after"
  | .from => "on or after"
  | .before => "before"
  | .through => "on or before"

def succeeds (cut event : Nat) : Side → Bool
  | .after => cut < event
  | .from => cut ≤ event
  | .before => event < cut
  | .through => event ≤ cut

theorem cutoff_day (n : Nat) : succeeds n n .after = false ∧ succeeds n n .from = true ∧
    succeeds n n .before = false ∧ succeeds n n .through = true := by simp [succeeds]

structure Test where
  event : Event
  side : Side
  cutoff : Date

def testAt (t : Test) (kind : Event) (date : Date) : Option Bool :=
  if date.valid && t.cutoff.valid && t.event == kind then
    some (succeeds t.cutoff.stamp date.stamp t.side) else none

theorem wrong_event (t : Test) (k : Event) (d : Date) (h : k ≠ t.event) :
    testAt t k d = none := by simp [testAt,Ne.symm h]

def uniform (side : Side) (cut lo hi : Nat) : Option Bool :=
  let a := succeeds cut lo side
  if a == succeeds cut hi side then some a else none

theorem every_day (side : Side) (cut lo hi d : Nat) (b : Bool)
    (inside : lo ≤ d ∧ d ≤ hi) (verified : uniform side cut lo hi = some b) :
    succeeds cut d side = b := by
  unfold uniform at verified
  dsimp only at verified
  split at verified
  · rename_i h
    have low := Option.some.inj verified
    have high := (eq_of_beq h).symm.trans low
    clear verified h
    cases side <;> cases b <;> simp [succeeds] at low high ⊢ <;> omega
  · contradiction

def ends (k : Event) (year : Nat) :=
  let jan := year*10000 + 101
  let dec := year*10000 + 1231
  match k with
  | .yearStart => (jan,jan)
  | .yearEnd => (dec,dec)
  | _ => (jan,dec)

def calendar (t : Test) (y : Nat) :=
  let dates := ends t.event y
  uniform t.side t.cutoff.stamp dates.1 dates.2

theorem calendar_sound (t : Test) (year : Nat) (d : Date) (b : Bool)
    (ok : t.cutoff.valid = true) (valid : d.valid = true)
    (inside : (ends t.event year).1 ≤ d.stamp ∧ d.stamp ≤ (ends t.event year).2)
    (observed : calendar t year = some b) : testAt t t.event d = some b := by
  simp only [testAt,ok,valid,beq_self_eq_true,Bool.and_self,↓reduceIte]
  exact congrArg some (every_day _ _ _ _ _ b inside observed)

/-- The reader reconstructs the words and validates the printed date
    independently of the USLM date attribute. One bundle can serve
    multiple amendments with equal temporal tests. -/
structure Checked where
  test : Test
  eventWords : String
  sideWords : String
  printedStamp : Nat
  before : Option Bool
  current : Option Bool
  next : Option Bool
  wording : test.event.phrase = eventWords ∧ test.side.phrase = sideWords
  dateOk : test.cutoff.valid = true ∧ test.cutoff.stamp = printedStamp
  verified : calendar test 2024 = before ∧ calendar test 2025 = current ∧ calendar test 2026 = next

structure Amendment where
  anchor : Evidence.Anchor
  authority : String
  timing : Checked

end TaxLaw.Time
