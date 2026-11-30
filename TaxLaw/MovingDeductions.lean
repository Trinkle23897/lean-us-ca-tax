import TaxLaw.MovingEvidence

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open CodeConstructionLaw (Plan clause readPlan Judgments)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def employeeTest : Relocate.Test → Bool
  | .employee w => w ≥ 39
  | _ => false
def mixedTest : Relocate.Test → Bool
  | .combinedEmployment a b => a ≥ 39 && b ≥ 78
  | _ => false
def interrupted : Relocate.Test → Bool
  | .deathOrDisability => true
  | _ => false
def employerChange : Relocate.Test → Bool
  | .employerTransferAfterQualifyingStart
  | .involuntarySeparationOtherThanMisconductAfterQualifyingStart => true
  | _ => false

theorem all_time_tests (t : Relocate.Test) :
    Relocate.satisfied t =
      (employeeTest t || mixedTest t || interrupted t || employerChange t) := by
  cases t <;> simp [Relocate.satisfied,employeeTest,mixedTest,interrupted,employerChange]

/-- Read §217 as operative federally in 2025 or as incorporated by §17201.1.
    Inputs to the time tests are full-time weeks after arrival in the general
    location. The two spouses' weeks are never added together. -/
def movingRows (asIncorporatedByCA : Bool) (m : MoveRecord) : Plan Effect :=
  let x := expenseMove m
  let facts := documentedMove m
  let result := Relocate.result asIncorporatedByCA x
  let a := m.purpose
  let pcs := Relocate.military x
  let separate := x.event == .authorizedSpouseOrDependentPCS
  let retire := x.event == .retireeFromAbroad
  let survivor := x.event == .survivorReturnFromAbroadWithinSixMonths
  let suspended := !asIncorporatedByCA && !pcs
  let showRule := fun (ok : Bool) (s : String) =>
    clause (facts ∧ ok) suspended (Effect.instruction s)
  let amount := fun (ok : Bool) (n : Nat) =>
    clause (facts ∧ ok) suspended (Effect.dollars n)
  let either := fun (test : Relocate.Test → Bool) => test m.head || m.jointSpouse.any test
  let distance := decide (x.distanceToFormerWork + 50 ≤ x.distanceToNewWork)
  let foreign := abroad a
  let goods := byItem m.receiptsNetOfGovernmentBenefits
  let prior := decide (m.previouslyDeductedByElection > 0)
  let recapture := prior && m.firstSubsequentYearTimeFailsAtClose
  let sole := a.job == .soleUnincorporatedOwnerPerformingServices
  let partner := a.job == .activeBusinessPartner
  ⟨"US:217",[
    [clause (¬facts) False (.review "Check routes, time, allowance and survivor dates."),
     amount result.allowed result.deducted],
    [amount result.allowed (Relocate.cost x)],
    [amount result.allowed (x.householdTransport+x.qualifyingInTransitStorage)],
    [amount result.allowed x.travelExcludingMeals],
    [showRule true "Exclude meal expenses."],
    [showRule true "Require household membership and both principal abodes for other individuals."],
    [showRule (!pcs && !result.allowed) "No current deduction."],
    [showRule (!pcs && distance) "Distance test met."],
    [showRule (!pcs && distance && m.oldRoutes.isSome) "Additional distance at least 50 miles."],
    [showRule (!pcs && distance && m.oldRoutes.isNone) "First workplace at least 50 miles away."],
    [showRule (either employeeTest || either mixedTest) "Time test met by one individual."],
    [showRule (either employeeTest) "39 employee weeks within the first 12 months."],
    [showRule (either mixedTest) "78 qualifying weeks during the first 24 months, including 39 in the first 12."],
    [showRule (!pcs) "Use shortest commonly travelled routes."],
    [showRule (either interrupted || either employerChange) "Time condition waived."],
    [showRule (either interrupted) "Death or disability prevented satisfaction."],
    [showRule (either employerChange) "Qualifying involuntary separation or transfer for the employer after expected full-time work."],
    [showRule result.revisitTimeTest "Deduct by election and revisit the time test."],
    [showRule recapture "Prior election deduction must be included under (d)(3)."],
    [amount prior m.previouslyDeductedByElection],
    [showRule recapture "Test impossible at the close of the first applicable later year."],
    [amount recapture (recaptureMoving m)],
    [clause True False (.instruction "Subsection (e) repealed.")],
    [showRule (sole || partner) "Self-employed individual."],
    [showRule sole "Performs personal services as owner of the entire unincorporated business."],
    [showRule partner "Performs personal services as a partner of the business."],
    [showRule pcs "Active duty, military orders and permanent station change."],
    [showRule pcs "Waive distance and time limitations."],
    [amount pcs (militaryBenefits m),
     showRule pcs "No inclusion or Defense or Transportation Secretary reporting for the excluded benefits."],
    [showRule separate "Apply the special rule for furnished expenses and different family routes."],
    [showRule separate "Treat the spouse as commencing employment at the new location."],
    [showRule separate "Waive subsection (c)."],
    [showRule foreign "Apply the foreign storage rules."],
    [amount foreign (goods .freightToOrFromForeignStorage)],
    [amount foreign (goods .storageWhileForeignPrincipalWorkplace)],
    [showRule foreign "New principal workplace abroad."],
    [showRule true "Include US possessions in the United States for (h) and (i)."],
    [showRule (retire || survivor) "Qualifying return to the United States."],
    [showRule (retire || survivor) "Deem domestic employment and exclude subsection (h)."],
    [showRule (retire || survivor) "Waive the time test only."],
    [showRule retire "Qualified retiree."],
    [showRule (a.formerWork == .foreign && a.formerHome == .foreign) "Former workplace and home abroad."],
    [showRule (a.bonaFideRetirement && a.newHome != .foreign) "Domestic return for bona fide retirement."],
    [showRule survivor "Qualified survivor."],
    [showRule (a.survivingSpouseOrDependent && a.formerWork == .foreign) "Decedent's workplace abroad at death."],
    [showRule (survivorFromAbroad a) "From the shared foreign residence to the US, beginning within six months."],
    [clause True False (.instruction "Treasury prescribes implementing regulations.")],
    [clause (¬asIncorporatedByCA) pcs (.instruction "Suspended in 2025."),
     clause asIncorporatedByCA False (.instruction "RTC 17201.1(b) removes the suspension.")],
    [clause a.nonmilitaryIntelligenceEmployeeOrAppointeeRequiredToRelocate
        (¬intelligenceException a 2025) (.instruction "Equal treatment under (g).")]]⟩

inductive MovingQuery where
  | workMove (asIncorporatedByCA : Bool) (facts : MoveRecord)
  deriving Repr, ToJson, FromJson

def movingPlan : MovingQuery → Plan Effect
  | .workMove ca m => movingRows ca m

abbrev movingExpensesRule := readPlan movingPlan
theorem movingExpenses_cases (k : String) (x : MovingQuery) (v : Judgments Effect) :
    resolve (movingExpensesRule k) x = some v ↔ permits (movingExpensesRule k) x v :=
  prescribed_effect _ _ _

structure MovingHome where
  owner : Personal.Input
  move : MoveRecord
  netCostsTimelyMoveAndFinalWagesConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure MovingBill where
  federal : Relocate.Result
  california : Relocate.Result
  caAdjustment : Int
  militaryExcludedSeparately : Nat
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr, ToJson, DecidableEq

def movingTaxes (r : MovingHome) : Option MovingBill := do
  if !documentedMove r.move || recaptureMoving r.move > 0 then none
  else
    let b ← (Relocate.claimant ⟨r.owner,expenseMove r.move,r.netCostsTimelyMoveAndFinalWagesConfirmed⟩).toOption
    return ⟨b.federal,b.california,b.caAdjustment,militaryBenefits r.move,
      b.owner.federal.line.netTax,b.owner.california.netTax,b.owner.netTax⟩

def movingTaxRule (k : String) (q : MovingHome) : Option (Resolution MovingBill) :=
  if k == "US:217" || k == "17201.1" then (movingTaxes q).map fun r => .onlyWhen true r r else none
theorem movingTax_cases (k : String) (x : MovingHome) (v : MovingBill) :
    resolve (movingTaxRule k) x = some v ↔ permits (movingTaxRule k) x v :=
  prescribed_effect _ _ _
def differentRoutes (short : Nat) : MovingHome := ⟨Cases.baseline,officeRelocation short,true⟩

end TaxLaw.IncomeDeductionsLaw
