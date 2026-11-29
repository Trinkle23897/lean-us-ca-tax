import TaxLaw.Options
import California.Sourcing
import California.Income

namespace TaxLaw.OptionSource
open California Lean
/-! Pub. 1004. One 2025 exercise, recognized at exercise, taxable
    capital gains only, no business situs or residence exceptions.
    The supplied 540NR source lines exclude this ISO only. -/
structure Facts where
  residentPeriod : Option (Date × Date)
  grantToExercise : Enterprise.Factor
  verifiedWorkdayMethodAndNoBusinessSitus : Bool
  deriving Repr, ToJson, FromJson

def inside (p : Facts) (d : Date) :=
  p.residentPeriod.any fun (start,finish) => start.stamp ≤ d.stamp && d.stamp ≤ finish.stamp

def validRange (r : Residence) (p : Facts) :=
  match r,p.residentPeriod with
  | .nonresident _, none => true
  | .partYear _, some (a,b) =>
    a.valid2025 && b.valid2025 && a.stamp ≤ b.stamp && (a.stamp > 20250101 || b.stamp < 20251231)
  | _,_ => false

def earned (p : Facts) (day : Date) (income : Nat) :=
  if inside p day then (income : Int)
  else nearest (income*p.grantToExercise.here : Nat) p.grantToExercise.total

def capital (p : Facts) (day : Date) (gain : Int) := if inside p day then gain else 0

theorem workday_consistency (p : Facts) (day : Date) (income : Nat)
    (someDays : p.grantToExercise.total ≠ 0) (valid : p.grantToExercise.here ≤ p.grantToExercise.total) :
    Sourcing.wages income (inside p day) p.grantToExercise = some (earned p day income) := by
  cases h : inside p day <;>
    simp [earned,h,Sourcing.wages,Enterprise.singleSales,someDays,Nat.not_lt.mpr valid] <;> omega

structure Contribution where
  wages : Int
  capital : Int
  exerciseAMT : Int
  deriving DecidableEq, Repr, ToJson

def costs (p : Facts) (x : ISO.Exercise) (opt : ISO.Effects) :=
  let sales := x.sales2025.zip opt.sales
  Contribution.mk
    (sales.map (fun (s,r) => earned p s.day r.wages)).sum
    (sales.map (fun (s,r) => capital p s.day r.gain)).sum
    (earned p x.exercised opt.exerciseAddition)

def adjust (src : Source) (a : Contribution) : Source :=
  ⟨src.agi + a.wages + a.capital,src.amtAdjustment + a.exerciseAMT⟩

theorem separate_additions (src : Source) (a : Contribution) :
    (adjust src a).agi + (adjust src a).amtAdjustment =
      (src.agi + src.amtAdjustment) + (a.wages + a.capital + a.exerciseAMT) := by
  simp only [adjust]; omega

def includeSource (c : California.Facts) (grant : Option ISO.Exercise) (opt : ISO.Effects)
    (source : Option Facts) : Except String (Residence × Option Contribution) := do
  match source with
  | none =>
    if c.residence.source?.isSome && grant.isSome then throw "540NR grant needs workdays and residence dates"
    return (c.residence,none)
  | some p =>
    let some x := grant | throw "Missing grant for option source"
    if !validRange c.residence p || !p.verifiedWorkdayMethodAndNoBusinessSitus ||
        p.grantToExercise.total == 0 || p.grantToExercise.here > p.grantToExercise.total ||
        x.exercised.year != 2025 || x.rightsFree.map ISO.Vest.day != some x.exercised ||
        opt.sales.any (fun d => d.gain < 0) || opt.sales.length != x.sales2025.length then
      throw "Review allocation period, residence, subsequent dispositions or 540NR losses"
    let a := costs p x opt
    match c.residence with
    | .partYear s => return (.partYear (adjust s a),some a)
    | .nonresident s => return (.nonresident (adjust s a),some a)
    | .resident => throw "Full-year resident uses worldwide figures directly"

end TaxLaw.OptionSource
