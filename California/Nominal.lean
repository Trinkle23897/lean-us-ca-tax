import California.Year

/-! Literal dollar comparisons and nominal deadlines. Indexing, the applicable
    base, service, exceptions, extensions and final deadlines are external. -/
namespace California.Statute

private def underHundred (n : Nat) : String :=
  let ones := #["zero","one","two","three","four","five","six","seven","eight","nine",
    "ten","eleven","twelve","thirteen","fourteen","fifteen","sixteen","seventeen","eighteen","nineteen"]
  let tens := #["","","twenty","thirty","forty","fifty","sixty","seventy","eighty","ninety"]
  if n < 20 then (ones[n]?).getD "" else
  let t := (tens[n / 10]?).getD ""
  if n % 10 == 0 then t else t ++ "-" ++ (ones[n%10]?).getD ""

private def underThousand (n : Nat) :=
  if n < 100 then underHundred n else
  let h := underHundred (n/100) ++ " hundred"
  if n % 100 == 0 then h else h ++ " " ++ underHundred (n%100)

private def triplet (n : Nat) :=
  (if n < 10 then "00" else if n < 100 then "0" else "") ++ toString n

/-- Both representations come from the same number. A false transcription
    of either cannot discharge the source equality in Clause.anchor. -/
def dollarText (n : Nat) : String :=
  if n ≥ 1000000000000 then "" else
  if n == 0 then "zero dollars ($0)" else
  let parts := [(n / 1000000000," billion"),(n / 1000000 % 1000," million"),
                (n / 1000 % 1000," thousand"),(n % 1000,"")]
  let words := String.intercalate " " (parts.filterMap fun (k,s) =>
    if k == 0 then none else some (underThousand k ++ s))
  let digits := match parts.dropWhile (fun p => p.1 == 0) with
    | [] => ""
    | (first,_) :: rest => toString first ++ String.join (rest.map fun p => "," ++ triplet p.1)
  words ++ (if n == 1 then " dollar ($" else " dollars ($") ++ digits ++ ")"

inductive Comparison where
  | lt | le | gt | ge | eq
  deriving Lean.ToJson, DecidableEq

def comparison? : String → Option Comparison
  | "less than" | "below" => some .lt
  | "not more than" | "no more than" | "not greater than" | "not be more than"
  | "not exceed" | "not to exceed" | "not exceeding" | "not in excess of"
  | "up to" | "less than or equal to" | "or less" => some .le
  | "more than" | "greater than" | "in excess of" | "exceed" | "exceeds"
  | "exceeding" | "over" => some .gt
  | "at least" | "not less than" | "no less than" | "not be less than"
  | "greater than or equal to" | "or more" => some .ge
  | "equal to" | "equals" => some .eq
  | _ => none

def Comparison.test (c : Comparison) (value literal : Int) : Bool :=
  match c with
  | .lt => value < literal | .le => value ≤ literal
  | .gt => value > literal | .ge => value ≥ literal
  | .eq => value == literal

def amountText (cue : String) (n : Nat) : String :=
  if (comparison? cue).isNone || n ≥ 1000000000000 then ""
  else if cue == "or less" || cue == "or more" then dollarText n ++ " " ++ cue
  else cue ++ " " ++ dollarText n

def testCents (cue : String) (dollars : Nat) (cents : Int) :=
  (comparison? cue).map (fun op => op.test cents (100 * (dollars : Int)))

theorem exact_cent_boundary (threshold : Nat) :
    let x := 100 * (threshold : Int)
    testCents "exceeds" threshold x = some false ∧
    testCents "exceeds" threshold (x + 1) = some true ∧
    testCents "not exceed" threshold x = some true := by
  simp [testCents, comparison?, Comparison.test]
  omega

def tomorrow (d : Date) : Date :=
  let next := {d with day := d.day+1}
  if next.valid then next else
  if d.month == 12 then ⟨d.year+1,1,1⟩ else ⟨d.year,d.month+1,1⟩

def plusDays : Nat → Date → Date
  | 0, d => d
  | n+1, d => plusDays n (tomorrow d)

theorem tomorrow_valid (d : Date) (ok : d.valid = true) : (tomorrow d).valid = true := by
  unfold tomorrow
  dsimp only
  split
  · assumption
  · split
    · simp [Date.valid]
    · simp only [Date.valid, Bool.and_eq_true, decide_eq_true_eq] at *
      split <;> grind

theorem plusDays_valid (n : Nat) (d : Date) (ok : d.valid = true) :
    (plusDays n d).valid = true := by
  induction n generalizing d with
  | zero => exact ok
  | succ n ih => exact ih _ (tomorrow_valid d ok)

theorem century :
    plusDays 2 ⟨1900,2,28⟩ = ⟨1900,3,2⟩ ∧ plusDays 2 ⟨2000,2,28⟩ = ⟨2000,3,1⟩ := by decide +kernel

end California.Statute
