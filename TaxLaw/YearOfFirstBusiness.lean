import TaxLaw.StartingYearsAndRates
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CompanyLife (Commences)
open CompanyGroupLaw (UnionFormation CommencementReturn startupRule startupBalance smallFirstYear)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- The inputs are tax measured at each indicated year's law and rate,
-- including its minimum. Once two short years occur, §23222a controls
-- the current-year adjustment. A closing year has no succeeding measure.
def firstYearAmounts (first : Bool) (x : Commences) : Finding :=
  let f := startupRule (if first then .initial else .separateYear) x
  let (netFirst,pre,assessed,_,next,_) := CompanyLife.transitionThen x
  let amount := if !x.yearTwoFull || x.terminal23332 then
    (CompanyLife.nextShort x).2.1 else assessed
  let advance := !x.yearOneFull || !x.yearTwoFull
  let ok := f.isSome
  let ordinaryExit := ok && x.terminal23332 && !advance
  instructionIf ok "First year uses its net income after the applicable minimum tax credit. File within two months and fifteen days after close." ++
    amountIf ok netFirst ++
    instructionIf (ok && advance) "Prepay using first-year income under second-year law on the ordinary payment schedule. Adjust on the second return due within two months and fifteen days after close." ++
    amountIf (ok && advance) pre ++ amountIf (ok && !ordinaryExit) amount ++
    amountIf (ok && advance) (amount - pre) ++
    optionalAmount (next.filter (fun _ => ok && !x.terminal23332)) ++
    reviewIf ordinaryExit "Use the §23332 computation for an exit outside the short-year sequence."

def successiveYearAmounts (x : Commences) : List Finding :=
  let ok := (startupRule .successiveShort x).isSome
  let (pre,tax,full,_) := CompanyLife.nextShort x
  [instructionIf ok "Continue prepayments. The last short measure floors the first full period unless §23332 applies." ++
      amountIf ok pre ++ amountIf (ok && !x.terminal23332) tax,
   amountIf (ok && full && !x.terminal23332) x.secondMeasuredAtThirdRate ++
     instructionIf (ok && full && !x.terminal23332) "Return to the ordinary §23222 sequence.",
   amountIf (ok && x.terminal23332) tax,
   instructionIf ok "Business commenced before January 1, 1972."]

def oldIncomeStart (x : Commences) : List Finding :=
  let ok := (startupRule .fromIncomeOld x).isSome
  [instructionIf ok "Prior Chapter 3 taxation overrides §§23222 and 23223.",
   instructionIf ok "Apply Chapter 3 for the whole starting year.",
   amountIf ok x.secondMeasured,
   amountIf (ok && !x.terminal23332) x.secondMeasuredAtThirdRate,
   instructionIf ok "Returns for years two and three are due on day 15 of the third month after the close of year two.",
   instructionIf ok "Business commenced before January 1, 1972."]

inductive StartingYears where
  | union23221 (x : UnionFormation)
  | first23222 (x : Commences)
  | short23222a (x : Commences)
  | later23223 (x : Commences)
  | income23224 (x : Commences)
  | chapter232245 (x : Commences)
  | balance23225 (x : CommencementReturn)
  | deferred23226 (x : CommencementReturn)
  deriving Repr, FromJson, ToJson

def firstBusinessPlan : StartingYears → Plan Effect
  | .union23221 x =>
    let due := CompanyGroupLaw.payAtFormation x
    ⟨"23221",[optionalAmount (due.map Prod.snd) ++
      instructionIf (due.any Prod.fst) "FTB certifies the individual or class exemption or waiver to the Secretary of State." ++
      instructionIf (due.any (fun d => !d.1)) "Prepay through the Secretary of State with articles or foreign qualification papers. The Secretary transmits it to FTB.",
      instructionIf (x.year ≥ 2001) "Operative from January 1, 2001."]⟩
  | .first23222 x => ⟨"23222",[firstYearAmounts true x,
      instructionIf (x.year < 1972) "Pre-1972 commencement."]⟩
  | .short23222a x => ⟨"23222a",successiveYearAmounts x⟩
  | .later23223 x =>
    ⟨"23223",[firstYearAmounts false x ++ instructionIf ((startupRule .separateYear x).isSome)
      "Commencement after incorporation or qualification. Allow credit for the §23153 amount payable that year.",
      instructionIf (x.year < 1972) "Pre-1972 commencement."]⟩
  | .income23224 x => ⟨"23224",oldIncomeStart x⟩
  | .chapter232245 x =>
    let ok := (startupRule .fromIncome x).isSome
    ⟨"23224.5",[instructionIf ok "Chapter 3 measures the entire starting taxable year.",
      instructionIf ok "For §§23151.1 and 23183.1 the next taxable year is the commencing year."]⟩
  | .balance23225 x =>
    let balance := (startupBalance x).1
    ⟨"23225",[amountIf x.under23222through23224_5 balance ++
      instructionIf (balance > 0) "Pay the excess under Part 10.2, Chapter 2, Article 2 beginning with §18601."]⟩
  | .deferred23226 x =>
    ⟨"23226",[instructionIf (startupBalance x).2
      "FTB may distribute or apportion the deferred income or related deductions on its necessity finding."]⟩

abbrev firstBusinessYearsRule := readPlan firstBusinessPlan
theorem firstBusinessYears_cases (k : String) (q : StartingYears) (v : Judgments Effect) :
    resolve (firstBusinessYearsRule k) q = some v ↔ permits (firstBusinessYearsRule k) q v :=
  prescribed_effect _ _ _

def startupDeferred : CommencementReturn := ⟨true,1326,800,true,false,true⟩
def pre1972ShortYear := smallFirstYear 1971 false true
def shortPeriodThenExit := {pre1972ShortYear with terminal23332 := true, secondMeasured := 100}
theorem chapter_changes_at_1972 :
    startupRule .fromIncome (smallFirstYear 1971 true false) = none ∧
    startupRule .fromIncomeOld (smallFirstYear 1972 true false) = none ∧
    (startupRule .fromIncome (smallFirstYear 1972 true false)).isSome ∧
    startupRule .initial (smallFirstYear 2025 false true) = none := by decide +kernel
theorem closing_year_ends_short_sequence :
    startupRule .successiveShort pre1972ShortYear = some (.duringShortSequence 1300 1300 true) ∧
    startupRule .successiveShort {pre1972ShortYear with yearTwoFull := false} =
      some (.duringShortSequence 1300 1000 false) ∧
    startupRule .successiveShort shortPeriodThenExit = some (.duringShortSequence 1300 200 true) :=
  by decide +kernel
theorem credit_union_waiver :
    CompanyGroupLaw.payAtFormation ⟨2000,true,false⟩ = none ∧
    CompanyGroupLaw.payAtFormation ⟨2001,true,false⟩ = some (false,25) ∧
    CompanyGroupLaw.payAtFormation ⟨2025,true,true⟩ = some (true,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
