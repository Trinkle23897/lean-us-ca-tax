import TaxLaw.PrintedTerm
namespace TaxLaw.Quoted
open Lean
open California.Statute
structure Coefficient where
  top : Nat
  bottom : Nat
  deriving FromJson,ToJson,Repr,DecidableEq

inductive Glyph where | half | quarter | threeQuarters | third | twoThirds | eighth | threeEighths
  deriving FromJson,ToJson,Repr,DecidableEq

def glyph : Glyph → String × Nat × Nat
  | .half => ("½",1,2)
  | .quarter => ("¼",1,4)
  | .threeQuarters => ("¾",3,4)
  | .third => ("⅓",1,3)
  | .twoThirds => ("⅔",2,3)
  | .eighth => ("⅛",1,8)
  | .threeEighths => ("⅜",3,8)

inductive WrittenPart where
  | oneHalf | oneFourth | oneQuarter | threeQuarters | oneTenth | oneEighth | oneThousandth
  deriving FromJson,ToJson,Repr,DecidableEq

def named : WrittenPart → String × Nat × Nat
  | .oneHalf => ("one-half",1,2)
  | .oneFourth => ("one-fourth",1,4)
  | .oneQuarter => ("one-quarter",1,4)
  | .threeQuarters => ("three-quarters",3,4)
  | .oneTenth => ("one-tenth",1,10)
  | .oneEighth => ("one-eighth",1,8)
  | .oneThousandth => ("one-thousandth",1,1000)

inductive Numeral where
  | digits (integer scale : Nat)
  | caml (whole upper lower : Nat)
  | printed (whole : Nat) (symbol : Glyph) (ofOne : Bool)
  | words (part : WrittenPart)
  deriving FromJson,ToJson,Repr,DecidableEq

def bounded : Numeral → Bool
  | .digits _ p => p ≤ 6
  | .caml _ n d => n > 0 && n < d && d ≤ 8
  | .printed w _ one => !one || w == 0
  | .words _ => true

def ratio : Numeral → Coefficient
  | .digits v p => ⟨v,100*10^p⟩
  | .caml w n d => ⟨w*d+n,100*d⟩
  | .printed w g _ => let (_,n,d) := glyph g; ⟨w*d+n,100*d⟩
  | .words p => let (_,n,d) := named p; ⟨n,100*d⟩

def wholeText (n : Nat) := if n == 0 then "" else toString n

def Numeral.render : Numeral → String
  | .digits v 0 => toString v
  | .digits v p =>
    let endDigits := toString (v % 10^p)
    toString (v / 10^p) ++ "." ++ String.ofList (List.replicate (p-endDigits.length) '0') ++ endDigits
  | .caml w n d => wholeText w ++ toString n ++ "/" ++ toString d
  | .printed w g ofOne => wholeText w ++ (glyph g).1 ++ (if ofOne then " of 1" else "")
  | .words p => (named p).1 ++ " of 1"

theorem rate_denominator (a : Numeral) (ok : bounded a) : (ratio a).bottom > 0 := by
  cases a with
  | digits v p => simp [ratio]; exact Nat.pow_pos (by decide)
  | caml w n d => simp [bounded] at ok; simp [ratio]; omega
  | printed _ g _ => cases g <;> simp [ratio,glyph]
  | words p => cases p <;> simp [ratio,named]

structure Percent where
  amount : Numeral
  cue : String
  deriving FromJson,ToJson,Repr,DecidableEq

def Percent.valid (p : Percent) := bounded p.amount && (p.cue == "" || (comparison? p.cue).isSome)

def Percent.render (r : Percent) :=
  let figure := r.amount.render ++ " percent"
  if r.cue == "" then figure
  else if r.cue == "or more" || r.cue == "or less" then figure ++ " " ++ r.cue
  else r.cue ++ " " ++ figure
end TaxLaw.Quoted
