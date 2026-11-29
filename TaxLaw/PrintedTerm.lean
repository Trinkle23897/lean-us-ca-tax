import TaxLaw.PrintedPeriod
namespace TaxLaw.Quoted
open Lean
open California.Statute (Meaning Comparison comparison?)

-- Capturing the named relation does not prove the right-hand criterion.
-- For an inclusive or exclusive clause, failure to meet this criterion
-- says nothing about other possible grounds for membership.
inductive Verb where | means | includes | excludes | shallMean | shallInclude | shallNotInclude | doesNotInclude
  deriving FromJson, ToJson, Repr, DecidableEq

def Verb.phrase : Verb → String
  | .means => "means" | .includes => "includes" | .excludes => "excludes"
  | .shallMean => "shall mean" | .shallInclude => "shall include"
  | .shallNotInclude => "shall not include" | .doesNotInclude => "does not include"

def Verb.meaning : Verb → Meaning
  | .means | .shallMean => .means
  | .includes | .shallInclude => .includes
  | .excludes | .shallNotInclude | .doesNotInclude => .excludes

structure Term where
  name : String
  verb : Verb
  criterion : String
  deriving FromJson, ToJson, Repr, DecidableEq

def Term.render (t : Term) := "“" ++ t.name ++ "” " ++ t.verb.phrase ++ " " ++ t.criterion ++ "."

def membership (t : Term) (name : String) (met : Option Bool) :=
  if t.name == name then met.bind t.verb.meaning.infer else none

def Entails (t : Term) (name : String) (met : Option Bool) (answer : Bool) :=
  t.name = name ∧
    ((t.verb.meaning = .means ∧ met = some answer) ∨
     (t.verb.meaning = .includes ∧ met = some true ∧ answer = true) ∨
     (t.verb.meaning = .excludes ∧ met = some true ∧ answer = false))

theorem entailment (t : Term) (name : String) (met : Option Bool) (answer : Bool) :
    membership t name met = some answer ↔ Entails t name met answer := by
  simp only [membership,Entails]
  cases t.verb.meaning <;> cases met with
  | none => simp
  | some m => cases m <;> cases answer <;> simp [Meaning.infer]

theorem no_converse (t : Term) (oneWay : t.verb.meaning ≠ .means) (k : String) :
    membership t k (some false) = none := by
  cases h : t.verb.meaning <;> simp_all [membership,Meaning.infer]

-- Numeric US print or dual CA print. Quoted figures can be indexed,
-- halved, pro-rated or superseded. Require the independently determined
-- operative amount to match the printed one before returning a comparison.
structure Threshold where
  dual : Bool
  cue : String
  dollars : Nat
  deriving FromJson, ToJson, Repr, DecidableEq

def digits (n : Nat) :=
  let tiers := [n/1000000000,n/1000000%1000,n/1000%1000,n%1000]
  match tiers.dropWhile (· == 0) with
  | [] => "0"
  | first::rest =>
    toString first ++ String.join (rest.map (fun x =>
      "," ++ (if x < 10 then "00" else if x < 100 then "0" else "") ++ toString x))

def Threshold.render (r : Threshold) :=
  if r.dual then California.Statute.amountText r.cue r.dollars else
  let cash := "$" ++ digits r.dollars
  if r.cue == "or more" || r.cue == "or less" then cash ++ " " ++ r.cue else r.cue ++ " " ++ cash

def compareCents (r : Threshold) (operative : Option Nat) (cents : Int) :=
  if operative == some r.dollars then California.Statute.testCents r.cue r.dollars cents else none

def relationCents (op : Comparison) (value cutoff : Int) : Prop :=
  match op with
  | .lt => value < cutoff | .le => value ≤ cutoff | .gt => value > cutoff
  | .ge => value ≥ cutoff | .eq => value = cutoff

def Satisfied (r : Threshold) (operative : Option Nat) (cents : Int) (answer : Bool) :=
  operative = some r.dollars ∧ ∃ op, comparison? r.cue = some op ∧
    (answer = true ↔ relationCents op cents (100*(r.dollars : Int)))

theorem cent_test (r : Threshold) (operative : Option Nat) (cents : Int) (b : Bool) :
    compareCents r operative cents = some b ↔ Satisfied r operative cents b := by
  simp [compareCents,California.Statute.testCents,Satisfied]
  cases h : comparison? r.cue with
  | none => simp
  | some q => cases q <;> cases b <;> simp [Comparison.test,relationCents]

theorem indexed_sum (r : Threshold) (operative : Option Nat) (x : Int)
    (different : operative ≠ some r.dollars) : compareCents r operative x = none := by
  simp [compareCents,different]
end TaxLaw.Quoted
