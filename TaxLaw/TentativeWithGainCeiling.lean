import TaxLaw.CharityBaseAndCohorts
import TaxLaw.StateRatesAndTables
import TaxLaw.AnnualMinimumBrackets
import TaxLaw.GrossAndTentative
import TaxLaw.RankingMinimumCredits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open MinimumLaw (Schedule Band figures phaseEnd BaseAmounts comparison)
open TaxCode.Individual (Filing)

def capitalThresholds55 (in26 : Bool) (s : Schedule) : Nat × Nat :=
  match in26,s with
  | false,.living f => ((TaxCode.Individual.C.maxZeroRate f).toNat,
                         (TaxCode.Individual.C.max15Rate f).toNat)
  | false,.estateTrust => (3250,15900)
  | true,.estateTrust => (3300,16250)
  | true,.living .mfj | true,.living .qss => (98900,613700)
  | true,.living .mfs => (49450,306850)
  | true,.living .hoh => (66200,579600)
  | true,.living .single => (49450,545500)

structure MinimumPerson55 where
  filer : Schedule
  ordinaryTaxBase : Int
  replacementWhenRegularComputedOnAnotherBase : Option Int := none
  adjustment56 : Int := 0
  adjustment58 : Int := 0
  preference57 : Nat := 0
  gainAfterAlternativeAdjustments : Nat := 0
  adjustedGain : Nat := 0
  unrecaptured : Nat := 0
  usedZeroBracket : Nat := 0
  usedFifteenBracket : Nat := 0
  -- Include §911 amounts in the ordinary base of the rate computation,
  -- and in the two preceding bracket occupancy inputs.
  stack911 : Nat := 0
  deriving Repr, ToJson, FromJson

def rawMinimum55 (x : MinimumPerson55) :=
  x.replacementWhenRegularComputedOnAnotherBase.getD x.ordinaryTaxBase +
    x.adjustment56 + x.adjustment58 + x.preference57

def separateAdd4 (b : Band) (x : MinimumPerson55) : Nat :=
  if x.filer == .living .mfs then
    min (4*b.basic.toNat) (4*(rawMinimum55 x-phaseEnd b).toNat / b.step.toNat)
  else 0

def exempt4 (b : Band) (x : MinimumPerson55) : Nat :=
  4*b.basic.toNat - 4*(rawMinimum55 x-b.begins).toNat / b.step.toNat

def excess4 (b : Band) (x : MinimumPerson55) : Nat :=
  4*(rawMinimum55 x).toNat + separateAdd4 b x - exempt4 b x

def minimum2628 (b : Band) (amount4 : Nat) : Nat :=
  26 * min amount4 (4*b.breakpoint.toNat) + 28*(amount4-4*b.breakpoint.toNat)

def room55 (next : Bool) (x : MinimumPerson55) : Nat × Nat :=
  let edges := capitalThresholds55 next x.filer
  let room := edges.1 - x.usedZeroBracket
  (room,edges.2 - room - x.usedFifteenBracket)

def alternativeSplit55 (next : Bool) (x : MinimumPerson55) : Capital.Bands :=
  let room := room55 next x
  let total := min x.gainAfterAlternativeAdjustments (x.adjustedGain+x.unrecaptured)
  Capital.allocate (excess4 (figures next x.filer) x+4*x.stack911)
    (4*x.adjustedGain) (4*total) (4*room.1) (4*room.2)

def ceiling55 (next : Bool) (x : MinimumPerson55) :=
  let u := alternativeSplit55 next x
  minimum2628 (figures next x.filer) u.ordinary.toNat +
    15*u.fifteen.toNat + 20*u.twenty.toNat + 25*u.twentyFive.toNat

def personalTMT55 (next : Bool) (x : MinimumPerson55) :=
  let b := figures next x.filer
  let ordinary := minimum2628 b (excess4 b x + 4*x.stack911)
  (min ordinary (ceiling55 next x) - minimum2628 b (4*x.stack911) + 200)/400

structure MinimumComputation where
  began : Nat
  personal : MinimumPerson55
  corporation : Bool := false
  applicable59k : Bool := false
  adjustedBookIncome : Int := 0
  foreignCredit59 : Nat := 0
  regular26WithoutAveraging : Nat
  foreign27 : Nat := 0
  recapture45or49or50or42 : Nat := 0
  baseErosionTax : Nat := 0
  factsReconciled : Bool
  subjectRegular : Bool := true
  deriving Repr, ToJson, FromJson

def minimumInputs55 (q : MinimumComputation) :=
  q.factsReconciled && (q.began==2025 || q.began==2026) &&
    q.foreign27+q.recapture45or49or50or42 ≤ q.regular26WithoutAveraging &&
    (q.corporation || q.personal.adjustedGain ≤ q.personal.gainAfterAlternativeAdjustments)

def comparable55 (q : MinimumComputation) :=
  q.regular26WithoutAveraging-q.foreign27-q.recapture45or49or50or42

def bill55 (q : MinimumComputation) : BaseAmounts :=
  let c := q.corporation && q.applicable59k
  let tentative :=
    if q.corporation then
      if c then Minimum.pct q.adjustedBookIncome.toNat 15 else 0
    else personalTMT55 (q.began==2026) q.personal
  comparison (tentative-q.foreignCredit59)
    (comparable55 q + if c then q.baseErosionTax else 0)

theorem minimum_plus_baseline (q : MinimumComputation) :
    (bill55 q).additionalTax + (bill55 q).comparativeRegular =
      max (bill55 q).comparativeRegular (bill55 q).tentative := by
  unfold bill55
  apply ((MinimumLaw.amount_not_twice _ _ _).mp rfl).2.2.1

def incomeMinimumRows (q : MinimumComputation) : List EstimateLine :=
  let ok := minimumInputs55 q && q.subjectRegular
  let c := ok && q.corporation && q.applicable59k
  let non := ok && !q.corporation
  let n := q.began==2026
  let x := q.personal
  let b := figures n x.filer
  let t := bill55 q
  let gain := alternativeSplit55 n x
  let e := excess4 b x + 4*x.stack911
  let b4 := 4*b.breakpoint.toNat
  let money := baseLine non
  let frac := fun v => fractionLine non v 400
  [baseLine ok t.additionalTax ++ missingEstimate (q.subjectRegular && !minimumInputs55 q)
     "Confirm §26 liability before farm averaging, gain character, §911 stacking and the 2025 or 2026 amounts.",
   baseLine ok t.tentative, baseLine ok t.comparativeRegular, baseLine ok t.tentative,
   money t.tentative, frac (minimum2628 b e),
   frac (26 * min e b4), frac (28*(e-b4)), money q.foreignCredit59,
   fractionLine non (excess4 b x) 4, baseLine (non && x.filer == .living .mfs) b.breakpoint.toNat,
   signedLine non (rawMinimum55 x), signedLine non (x.adjustment56+x.adjustment58),
   money x.preference57, signedLine non (x.replacementWhenRegularComputedOnAnotherBase.getD x.ordinaryTaxBase),
   baseLine c t.tentative, fractionLine c (15*q.adjustedBookIncome.toNat) 100,
   baseLine c q.foreignCredit59, baseLine (ok && q.corporation && !q.applicable59k) 0,
   frac (ceiling55 n x), frac (minimum2628 b gain.ordinary.toNat), money x.gainAfterAlternativeAdjustments,
   money (x.adjustedGain+x.unrecaptured), money x.adjustedGain, money x.unrecaptured,
   fractionLine non gain.zero.toNat 4 ++ money 0, frac (15*gain.fifteen.toNat),
   fractionLine non (min e (4*x.adjustedGain)-gain.zero.toNat) 4, money (room55 n x).2,
   frac (20*gain.twenty.toNat), frac (25*gain.twentyFive.toNat),
   taxLine non "Use §1(h) categories recomputed for the minimum tax.",
   baseLine ok (comparable55 q), baseLine ok q.regular26WithoutAveraging,
   taxLine ok "Apply §26 limits to credits."]

def annualMinimumRows (q : MinimumComputation) : List EstimateLine :=
  let n := q.began==2026
  let x := q.personal
  let b := figures n x.filer
  let on := minimumInputs55 q && !q.corporation && q.subjectRegular
  let joint := on && x.filer == .living .mfj
  let spouse := on && x.filer == .living .qss
  let separate := on && x.filer == .living .mfs
  let combined := joint || spouse
  let trust := on && x.filer == .estateTrust
  let single := on && !combined && !separate && !trust
  let basic := fun a => baseLine a b.basic.toNat
  let threshold := fun a => baseLine a b.begins.toNat
  let free := fractionLine on (exempt4 b x) 4
  let lev := baseLine on b.breakpoint.toNat
  [free, basic on,basic combined,basic joint,basic spouse,basic single,basic single,
   basic single,basic separate,basic trust,taxLine spouse "Use §2(a) and §7703.",free,
   threshold combined,threshold single,threshold (separate || trust),
   fractionLine separate (separateAdd4 b x) 4,
   lev,baseLine on 175000,numbers on 2011,lev,lev,basic trust,threshold trust,baseLine on 100,
   basic on,basic on,baseLine (combined || separate) 109400,baseLine single 70300,
   threshold on,baseLine (on && !trust) 1000000,threshold single,threshold trust,
   [clause on False (.rate 1 b.step.toNat)],taxLine on "Disapply §59(j).",
   basic (on && !trust) ++ threshold (on && !trust && !n),
   baseLine (on && !trust) (if single then 70300 else 109400),
   taxLine (on && !trust) "Apply §1(f)(3) with the substituted base year.",
   numbers (on && !trust) 2017,
   numbers (on && !trust) (if n then 2025 else 2017),
   basic (on && !trust) ++ threshold (on && !trust),
   baseLine (on && !trust) 100,
   taxLine (on && !trust) "Index substituted amounts once under §55(d)(4)(B)."]

def paragraphs55 (q : MinimumComputation) := incomeMinimumRows q ++ annualMinimumRows q

def stockExercise55 (year : Nat) : MinimumComputation :=
  let wages := 200000
  let basic := if year==2025 then 15750 else 16100
  let person : MinimumPerson55 :=
    {filer := .living .single, ordinaryTaxBase := wages-basic, adjustment56 := (basic:Int)+500000}
  {began := year, personal := person, factsReconciled := true,
   regular26WithoutAveraging := if year==2025 then
      (MinimumLaw.isoAssessment 200000 500000).grossRegular26WithoutAveraging
    else (1796600 + 24*(183900-105700)+50)/100}

theorem iso_alternative_matches_annual :
    MinimumLaw.allOf55 (MinimumLaw.isoAssessment 200000 500000) =
      some (bill55 (stockExercise55 2025)) := by decide +kernel

theorem exhaustion_changes_in26 :
    let x := (stockExercise55 2026).personal
    (exempt4 (figures false x.filer) x,exempt4 (figures true x.filer) x) =
      (278750,0) := by decide +kernel

theorem separate_income_past_zero :
    let x : MinimumPerson55 := {filer := .living .mfs,ordinaryTaxBase := 640201}
    let b := figures true x.filer
    (exempt4 b x,separateAdd4 b x) = (0,2) := by decide +kernel

theorem federal_minimum_positions (q : MinimumComputation) :
    (incomeMinimumRows q).length = 35 ∧ (annualMinimumRows q).length = 42 := by
  exact ⟨rfl,rfl⟩

end TaxLaw.IncomeDeductionsLaw
