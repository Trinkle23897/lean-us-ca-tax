import TaxLaw.FilmApplicationAndAudits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def statutoryFilmPool (p : Program) (fy : Nat) : Nat :=
  if !filmYearInRound p fy then 0 else
  match p with
  | .first => 100000000 | .second => if fy == 2015 then 230000000 else 330000000
  | .third => 330000000 | .fourth => 750000000

def exceptionalTVPool (p : Program) (fy : Nat) := p == .third && (fy == 2021 || fy == 2022)

/-- Remove earmarked carryover before apportioning the general pool. -/
def apportionedScreenDollars (p : Program) (r : FilmRound) :=
  let old := p == .first || p == .second
  let normal := filmYearInRound p r.fiscalYear
  let eligible := normal || (r.availableAfterRegularRounds &&
    ((p == .third && r.fiscalYear ≥ 2025) || (p == .fourth && r.fiscalYear ≥ 2030)))
  let carry := if old then r.priorUnused else r.inheritedUnused
  let charged := if (p == .third && r.fiscalYear == 2024) || (p == .fourth && r.fiscalYear == 2029)
                 then r.priorBorrowFromFinalYear else 0
  if !eligible then 0 else
    statutoryFilmPool p r.fiscalYear + r.discontinuedAward+r.unclaimedDifference+carry+
      (if normal && p != .first then r.reducedForJobs else 0)-charged

def screenPoolTotal (p : Program) (r : FilmRound) :=
  apportionedScreenDollars p r +
    (if p == .third || p == .fourth then r.priorUnused else 0) +
    (if exceptionalTVPool p r.fiscalYear then 90000000 else 0)

def firstTwoFilmPools (p : Program) (x : LightAndCamera) : List Finding :=
  let r := x.grantRound
  let y := r.fiscalYear
  let w := filmYearInRound p y
  let total := screenPoolTotal p r
  let check := instructionIf w
  let group := fun (n : Nat) => shareIf w (n*total) 100
  let first := p == .first
  List.flatten [
    [amountIf w total],
    if first then [amountIf w 100000000] else [amountIf (y == 2015) 230000000, amountIf (w && y > 2015) 330000000],
    [amountIf w r.priorUnused,amountIf w (r.discontinuedAward+r.unclaimedDifference)],
    if first then [amountIf w r.firstProgramExcessDemand ++ check "Treat excess as filed on first day of next fiscal year. Last opportunity that year.",
      amountIf w 10000000 ++ check "Maximum independent reserve."]
    else [amountIf w r.reducedForJobs,check "Allocate by project category.",
      group 5,group 35,group 20,group 40,
      check "Within sixty days release surplus to television, then higher-demand categories.",
      ratioIf w 5 100 ++ check "Permitted category variation by demand, applications or jobs ratio.",
      check "Later relocation seasons charged to ordinary TV category."],
    [check "Reduction requires two thirds of elected members of each house.",
     check "CFC allocates under statute and adopted regulations."]
  ]

def recentFilmPools (p : Program) (x : LightAndCamera) : List Finding :=
  let r := x.grantRound
  let core := apportionedScreenDollars p r
  let good := studioOrRound p x && r.independentUnusedWithinPrior ≤ r.priorUnused
  let special := exceptionalTVPool p r.fiscalYear
  let third := p == .third
  let group := fun (bp : Nat) => shareIf good (bp*core) 10000
  let remainder := r.priorUnused-r.independentUnusedWithinPrior
  let check := instructionIf true
  List.flatten [
    [amountIf good (screenPoolTotal p r) ++ reviewIf (!good) "Check funding year, residual allocations and prior independent carry.",
     amountIf good r.priorUnused,amountIf good r.independentUnusedWithinPrior,amountIf good remainder,
     amountIf good (r.discontinuedAward+r.unclaimedDifference),
     amountIf good r.reducedForJobs,amountIf good r.inheritedUnused],
    if third then
      [amountIf special 15000000,instructionIf special "Do not redirect relocation supplement.",
       instructionIf special "Any length or medium. Budget at least $1m per episode. At least one episode has 75% of photography days outside California and none has over 25% here.",
       amountIf special 75000000] else [],
    [check "Apportion among independent, feature, relocating and ordinary TV projects.",
     group (if third then 480 else 500) ++ group (if third then 320 else 500) ++ amountIf good r.independentUnusedWithinPrior,
     group 3500,group (if third then 1700 else 1500),group 4000 ++ amountIf good remainder,
     check "Unused relocation pool goes to TV then next relocation period.",
     check "Later relocation seasons use ordinary television pool.",
     check "Reduction requires two thirds of elected members of each house.",
     instructionIf x.stage.isSome "Bar regular allocation in same fiscal year.",
     check "CFC allocation authority under statute and regulations."]
  ]

def filmRankingRows (p : Program) (x : LightAndCamera) : List Finding :=
  let check := instructionIf true
  let c := x.screen
  let third := p == .third
  let fourth := p == .fourth
  let active := c.priorAnnualAward > 0
  let eligible := active && (!fourth || c.monthsSincePriorPhotography ≤ 18)
  let fromStudio := x.application.successorAfterExhaustionOrSixthYear
  let recurring := instructionIf eligible
  let rank := if p == .first then [check "First come, first served approval or rejection."] else
    List.flatten [
      [check "Allocate in statutory categories.",check "List highest jobs ratios first.",
       check "Award in descending order until exhausted.",
       ratioIf (!fromStudio) (10000+min 2500 x.application.commissionEconomicBonusBP) 10000],
      if third || fourth then [ratioIf (fromStudio && !active) 133 100] else [],
      [recurring "Priority for life of approved series, including qualifying pilot succession."],
      if fourth then [instructionIf (active && !eligible) "Waiver after eighteen months. Reapply.",
        amountIf active (recurringFilmAmount x),recurring "Correct projected or actual shortfall."] else [],
      if third || fourth then
        [recurring "May redirect up to all ordinary relocating credits.",
         recurring "May redirect up to all new TV credits.",recurring "May redirect up to all feature credits.",
         recurring "Borrow at most 25% from final fiscal year and charge back." ++
           dateIf eligible ⟨if third then 2025 else 2030,7,1⟩,
         recurring "Negotiate minimally disruptive reductions."] else []
    ]
  rank ++ [amountIf (filmYearInRound p x.grantRound.fiscalYear) (screenPoolTotal p x.grantRound)]
end TaxLaw.CorporateEarningsLaw
