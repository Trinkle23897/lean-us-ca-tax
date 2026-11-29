import TaxLaw.OtherLevies
namespace TaxLaw.EnterpriseLaw
open Lean
inductive Venue where
   | ordinary23151_1 (subdivision : String)
   | bank23181 (subdivision : String)
   | finance23183_1 (subdivision : String)
   | otherChTwo (label : String) | chThree | other
   deriving DecidableEq,Repr,ToJson,FromJson
def Venue.bankOrFinance : Venue → Bool
  | .bank23181 _ | .finance23183_1 _ => true
  | _ => false
def Venue.valid : Venue → Bool
  | .ordinary23151_1 s => ["a","b","c","d","e"].contains s
  | .bank23181 s => ["a","b","c","d","e","f"].contains s
  | .finance23183_1 s => ["a","b","c"].contains s
  | .otherChTwo s => !s.isEmpty
  | _ => true
inductive EventKind where
   | payment | collection | assessment
   deriving Repr,ToJson,FromJson,DecidableEq
structure LedgerEntry where
   atSection : Venue
   event : EventKind
   made : California.Date
   tax : Nat
   interest : Nat
   penalties : Nat
   deriving Repr,ToJson,FromJson,DecidableEq
structure ErrorOfLaw where
   posting : LedgerEntry
   proper : Venue
   deriving Repr,ToJson,FromJson
inductive Correction where
  | ordinary | finance | wrongChapter
def Moves (k : Correction) (a b : Venue) : Prop :=
   a ≠ b ∧ match k with
    | .ordinary => ∃ s t, a = .ordinary23151_1 s ∧ b = .ordinary23151_1 t
    | .finance => a.bankOrFinance ∧ b.bankOrFinance
    | .wrongChapter => a = .chThree ∧ b ≠ .other
def withinPower (k : Correction) (a b : Venue) :=
   a != b && match k,a,b with
    | .ordinary,.ordinary23151_1 _,.ordinary23151_1 _ => true
    | .finance,x,y => x.bankOrFinance && y.bankOrFinance
    | .wrongChapter,.chThree,y => y != .other
    | _,_,_ => false
theorem correction_authority (k : Correction) (a b : Venue) :
    withinPower k a b ↔ Moves k a b := by
   cases k <;> cases a <;> cases b <;> simp [withinPower,Moves,Venue.bankOrFinance]
def cognizable (x : ErrorOfLaw) := x.posting.made.valid && x.posting.atSection.valid && x.proper.valid
def repost (k : Correction) (x : ErrorOfLaw) :=
   if cognizable x then
    some (if withinPower k x.posting.atSection x.proper then {x.posting with atSection := x.proper} else x.posting)
   else none
def NewEntry (k : Correction) (x : ErrorOfLaw) (r : LedgerEntry) :=
   let f := Moves k x.posting.atSection x.proper
   cognizable x ∧ r.event = x.posting.event ∧ r.made = x.posting.made ∧ r.tax = x.posting.tax ∧
       r.interest = x.posting.interest ∧ r.penalties = x.posting.penalties ∧
      (f → r.atSection = x.proper) ∧ (¬f → r.atSection = x.posting.atSection)
theorem same_days_and_amounts (k : Correction) (x : ErrorOfLaw) (r : LedgerEntry) :
    repost k x = some r ↔ NewEntry k x r := by
   simp only [NewEntry,repost,←correction_authority]
   obtain ⟨⟨_,_,_,_,_,_⟩,p⟩ := x
   cases r;grind
end TaxLaw.EnterpriseLaw
