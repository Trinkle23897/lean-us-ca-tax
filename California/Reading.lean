import California.Code
import California.Procedure
import California.Nominal

/-! A reading is local to one clause. Context includes all exceptions and
    cross-references. A definition's right hand side is an input proposition.
    The statutory words themselves are retained as evidence. -/
namespace California.Statute
open Lean

inductive Meaning where
  | means | includes | excludes
  deriving Repr, ToJson

def Meaning.infer : Meaning → Bool → Option Bool
  | .means, b => some b
  | .includes, true => some true
  | .excludes, true => some false
  | _, false => none

theorem inclusion_is_one_way :
    Meaning.includes.infer false = none ∧ Meaning.excludes.infer false = none := ⟨rfl, rfl⟩

inductive Application where
  | applies | shall | shallNot | doesNot | exceptOtherwise
  deriving Repr, ToJson

def Application.adopted : Application → Bool
  | .shallNot | .doesNot => false
  | _ => true

inductive Event where
  | calendar | taxableBegin | taxableEnd
  deriving Repr, FromJson, ToJson, DecidableEq

inductive DateRule where
  | startsOn | starts | ends | repealed | endsOperative | operativeUntil
  | yearsFrom | operativeYearsFrom | yearsAfter | yearsEndingAfter
  deriving Repr, ToJson

def DateRule.test (rule : DateRule) (bound : Date) (event : Event) (d : Date) : Option Bool :=
  if !d.valid || !bound.valid then none else
  match rule, event with
  | .startsOn, .calendar | .starts, .calendar =>
    some (d.stamp ≥ bound.stamp)
  | .ends, .calendar | .repealed, .calendar | .endsOperative, .calendar | .operativeUntil, .calendar =>
    some (d.stamp < bound.stamp)
  | .yearsFrom, .taxableBegin | .operativeYearsFrom, .taxableBegin =>
    some (d.stamp ≥ bound.stamp)
  | .yearsAfter, .taxableBegin | .yearsEndingAfter, .taxableEnd =>
    some (d.stamp > bound.stamp)
  | _, _ => none

theorem no_double_switch (d : Date) (v : d.valid = true) :
    DateRule.startsOn.test d .calendar d = some true ∧
    DateRule.ends.test d .calendar d = some false := by simp [DateRule.test, v]

def dateText (d : Date) :=
  let months := ["January","February","March","April","May","June",
                 "July","August","September","October","November","December"]
  months[d.month-1]?.getD "" ++ " " ++ toString d.day ++ ", " ++ toString d.year

inductive Relation where
  | since | after | before
  deriving ToJson

structure Period where
  plural : Bool
  beginning : Bool
  op : Relation
  bound : Date
  limit : Option (String × Date)
  deriving ToJson

def Period.render (p : Period) :=
  let relation := match p.op with
    | .since => "on or after "
    | .after => "after "
    | .before => "before "
  let stop := (p.limit.map (fun (joiner, d) => joiner ++ "before " ++ dateText d)).getD ""
  "taxable year" ++ (if p.plural then "s " else " ") ++
    (if p.beginning then "beginning " else "ending ") ++ relation ++ dateText p.bound ++ stop

def Period.test (p : Period) (event : Event) (d : Date) : Option Bool :=
  let wanted := if p.beginning then Event.taxableBegin else Event.taxableEnd
  if event != wanted || !d.valid || !p.bound.valid || p.limit.any (fun s => !s.2.valid) then none
  else
    let initial : Bool := match p.op with
      | .since => decide (d.stamp ≥ p.bound.stamp)
      | .after => decide (d.stamp > p.bound.stamp)
      | .before => decide (d.stamp < p.bound.stamp)
    some (initial && !p.limit.any (fun s => d.stamp ≥ s.2.stamp))

inductive Reading where
  | irc (target topic : String) (effect : Application)
  | window (subject : String) (rule : DateRule) (bound : Date)
  | period (condition : Period)
  | meaning (term : String) (relation : Meaning) (criterion : String)
  | procedure (rule : Procedure) (phrase : String)
  | amount (cue : String) (dollars : Nat)
  | deadline (capital : Bool) (days : Nat)
  deriving ToJson

/-- For procedures the table of literal phrases and their readings is
    reviewed separately. No inferred synonym is accepted by the generator. -/
def Reading.render : Reading → String
  | .irc target topic effect =>
    let term := if topic == "" then "" else ", relating to " ++ topic ++ ","
    let verb := match effect with
      | .applies => " applies."
      | .shall => " shall apply."
      | .shallNot => " shall not apply."
      | .doesNot => " does not apply."
      | .exceptOtherwise => " shall apply, except as otherwise provided."
    "Section " ++ target ++ " of the Internal Revenue Code" ++ term ++ verb
  | .meaning term relation criterion =>
    let verb := match relation with
      | .means => " means "
      | .includes => " includes "
      | .excludes => " does not include "
    "“" ++ term ++ "”" ++ verb ++ criterion ++ "."
  | .period p => p.render
  | .window subject rule bound =>
    let d := dateText bound
    subject ++ " shall " ++ (match rule with
      | .startsOn => "become operative on " ++ d
      | .starts => "become operative " ++ d
      | .ends => "remain in effect only until " ++ d ++ ", and as of that date is repealed"
      | .repealed => "be repealed on " ++ d
      | .endsOperative => "remain operative only until " ++ d ++ ", and is repealed as of that date"
      | .operativeUntil => "remain operative until " ++ d ++ ", and as of that date is repealed"
      | .yearsFrom => "apply to taxable years beginning on or after " ++ d
      | .operativeYearsFrom => "be operative for taxable years beginning on or after " ++ d
      | .yearsAfter => "apply to taxable years beginning after " ++ d
      | .yearsEndingAfter => "apply to taxable years ending after " ++ d) ++ "."
  | .procedure _ phrase => phrase
  | .amount c n => amountText c n
  | .deadline capital n => (if capital then "Within " else "within ") ++ toString n ++ " days after"

inductive Question where
  | incorporation (target : String)
  | when (event : Event) (date : Date)
  | definition (term : String) (meetsCriterion : Option Bool)
  | process (facts : Facts)
  | amount (cents : Int)
  | deadline (trigger : Date)
  deriving FromJson, ToJson

/-- A successful date test establishes only this bound. In particular,
    it does not make the complete section applicable. -/
def Reading.apply? (rule : Reading) (contextVerified : Bool) (q : Question) : Option Answer :=
  if !contextVerified then none else
  match rule, q with
  | .irc t _ a, .incorporation target => if target == t then some (.irc a.adopted) else none
  | .window _ r d, .when event date => (r.test d event date).map Answer.condition
  | .period p, .when event date => (p.test event date).map Answer.condition
  | .meaning t m _, .definition term met =>
    if t == term then (met.bind m.infer).map Answer.member else none
  | .procedure p _, .process f => p.evaluate f
  | .amount cue dollars, .amount cents => (testCents cue dollars cents).map Answer.condition
  | .deadline _ days, .deadline trigger =>
    if trigger.valid then some (.nominalDeadline (plusDays days trigger)) else none
  | _, _ => none

theorem unresolved (r : Reading) (q : Question) : r.apply? false q = none := rfl

def citation (pages : List Code.Page) (loc : Nat × Nat) (idx : Nat) :=
  (Code.locate pages loc).bind (fun v => (v.body[idx]?).map (fun b => (v.key.version, b.text)))

/-- Proof-bearing link between a particular typed reading and a block of
    the public CAML snapshot. Leading labels and any following text are
    preserved. The proof certifies the words, not the legal interpretation. -/
structure Clause (pages : List Code.Page) where
  loc : Nat × Nat
  version : String
  block : Nat
  before : String
  rule : Reading
  after : String
  anchor : citation pages loc block = some (version, before ++ rule.render ++ after)

end California.Statute
