import TaxLaw.BaseYearSelection
import TaxLaw.ResearchReturn
import TaxLaw.ReceiptsAndAccounting
import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ExpenseLaw (Experiment Location)

/-- PL 119-21 §70302(f)(1), regular filing deadlines. Verify group receipts
    and all affected returns, any changed §280C election, and §6511 separately. -/
structure RetroResearch where
  aggregatedPre2025 : List Interest.Receipts
  taxShelter : Bool
  filed : Date
  section448AndElectionProcedureVerified : Bool
  deriving Repr, ToJson, FromJson

def canAmendResearch (x : RetroResearch) :=
  x.section448AndElectionProcedureVerified && x.filed.valid && 20250704 ≤ x.filed.stamp &&
  x.filed.stamp ≤ 20260706 && !x.taxShelter && AnnualTaxLaw.receiptsValid x.aggregatedPre2025 &&
  Interest.small x.aggregatedPre2025

inductive ResearchSpending where
  | experiment | developSoftware | useAllowance167Or611
  | acquireOrImproveLand | acquireOrImproveDepreciableOrDepletable | mineralExploration
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Whole dollars after §280C. Elapsed months at each calendar year-end
    are counted from midpoint (§174) or first benefit (§174A(c)). -/
structure ResearchOutlay where
  kind : ResearchSpending
  location : Location
  business : Bool
  amount : Nat
  spendingYear : Nat := 2025
  deductionYear : Nat := 2025
  amortizeFromBenefit : Option Nat := none
  deferrableCapitalOutlay : Bool := false
  electionYear : Nat := 2025
  timelyAdheredOrAuthorizedChange : Bool := false
  monthsBefore : Nat := 0
  monthsThrough : Nat := 0
  disposed : Option Date := none
  retroactive : Option RetroResearch := none
  timingAndClassificationVerified : Bool
  deriving Repr, ToJson, FromJson

def capitalAssetCost (x : ResearchOutlay) :=
  x.kind == .acquireOrImproveLand || x.kind == .acquireOrImproveDepreciableOrDepletable

def domesticVersion (x : ResearchOutlay) :=
  x.spendingYear == 2025 ||
    (2022 ≤ x.spendingYear && x.spendingYear ≤ 2024 && x.retroactive.any canAmendResearch)

def elapsedResearch (x : ResearchOutlay) :=
  let prior := 12 * (x.deductionYear - x.spendingYear)
  if x.location == .foreign then x.monthsBefore == prior-6 && x.monthsThrough == prior+6
  else x.monthsBefore ≤ prior && x.monthsThrough ≤ x.monthsBefore+12 &&
    (x.monthsBefore == 0 || x.monthsThrough == x.monthsBefore+12)

def yearOfResearch (x : ResearchOutlay) :=
  x.timingAndClassificationVerified && x.spendingYear ≤ x.deductionYear &&
  x.deductionYear ≤ 2025 && x.monthsBefore ≤ x.monthsThrough &&
  elapsedResearch x &&
  x.disposed.all (fun d => d.valid && x.spendingYear ≤ d.year && d.year ≤ x.deductionYear)

def chargeExperiment (x : ResearchOutlay) (months : Nat) : Experiment :=
  let s : Research.Schedule :=
    ⟨x.business,capitalAssetCost x || x.kind == .mineralExploration,
     x.location == .foreign,x.amount,x.amortizeFromBenefit,months,months⟩
  -- A valid retroactive election substitutes 2021 for 2024. Feed the
  -- selected edition to experimentCost after checking the actual election year.
  ⟨s,x.disposed.isSome,false,x.deferrableCapitalOutlay,2025,x.electionYear,
     x.timelyAdheredOrAuthorizedChange && x.electionYear ≤ x.spendingYear⟩

def eligibleResearchCost (x : ResearchOutlay) :=
  x.business && !capitalAssetCost x && x.kind != .mineralExploration

structure AnnualRecovery where
  previouslyDeducted : Nat
  thisYear : Nat
  remaining : Nat
  deriving Repr, DecidableEq, ToJson

def researchRecovery (x : ResearchOutlay) : Option AnnualRecovery := do
  guard (yearOfResearch x && eligibleResearchCost x)
  let overseas := x.location == .foreign
  guard (if overseas then 2022 ≤ x.spendingYear && x.amortizeFromBenefit.isNone
    else domesticVersion x)
  let law := if overseas then ExpenseLaw.ResearchLaw.foreign else .domestic
  let (through,remaining) ← ExpenseLaw.experimentCost law (chargeExperiment x x.monthsThrough)
  let (start,_) ← ExpenseLaw.experimentCost law (chargeExperiment x x.monthsBefore)
  let earlier := if x.deductionYear == x.spendingYear then 0 else start
  guard (earlier ≤ through)
  return ⟨earlier,through-earlier,remaining⟩

def foreignCostRows (x : ResearchOutlay) : CreditRows :=
  let foreign := x.location == .foreign && x.business
  let r := researchRecovery x
  let ok := foreign && r.isSome
  let v : AnnualRecovery := r.getD ⟨0,0,0⟩
  let during := ok && x.disposed.isSome
  [[money ok v.thisYear,requireReview (foreign && eligibleResearchCost x && !ok) "Check year, midpoint and expenditure classification"],
   [note ok "No immediate deduction"],
   [money ok v.remaining],
   [money ok x.amount],
   [countWhen ok 180,money ok v.thisYear,note ok "Start at the midpoint of the spending year"],
   [note foreign "Business research outside the US, Puerto Rico and US possessions"],
   [note (foreign && capitalAssetCost x) "Exclude acquisition or improvement",
    note (ok && x.kind == .useAllowance167Or611) "Include depreciation or depletion for use"],
   [note (foreign && x.kind == .mineralExploration) "Exclude mineral exploration"],
   [money (ok && x.kind == .developSoftware) x.amount],
   [note during "Continue amortization without an accelerated disposition deduction",
    note (during && x.disposed.any (·.stamp > 20250512)) "No reduction to amount realized",
    requireReview (during && x.disposed.any (·.stamp ≤ 20250512)) "Check disposition proceeds under the earlier §174(d)"]]

def domesticCostRows (x : ResearchOutlay) : CreditRows :=
  let here := x.location != .foreign && x.business
  let r := researchRecovery x
  let ok := here && r.isSome
  let v : AnnualRecovery := r.getD ⟨0,0,0⟩
  let deferred := ok && x.amortizeFromBenefit.isSome
  [[money (ok && !deferred) v.thisYear,
    note (ok && x.spendingYear < 2025) "Apply the small-business retroactive election and review §6511 separately",
    requireReview (here && eligibleResearchCost x && !ok) "Check applicable edition, benefit, election, §59(e) or disposition"],
   [note here "Domestic trade or business research including Puerto Rico and possessions"],
   [note deferred "Defer eligible capital expense by election"],
   [money deferred x.amount,money deferred v.remaining],
   [countWhen deferred (x.amortizeFromBenefit.getD 0),money deferred v.thisYear,
     note deferred "Start in the first benefit month"],
   [note deferred "Timely election including extensions. Continue the method and period unless change is approved",
    requireReview (here && x.amortizeFromBenefit.isSome && !deferred) "Verify eligibility, period, election year and continued adherence"],
   [note (here && capitalAssetCost x) "Exclude acquisition or improvement",
    note (ok && x.kind == .useAllowance167Or611) "Include depreciation or depletion for use"],
   [note (here && x.kind == .mineralExploration) "Exclude mineral exploration"],
   [money (ok && x.kind == .developSoftware) x.amount]]

def softwareOutlay (p : Location) : ResearchOutlay :=
  {kind := .developSoftware,location := p,business := true,amount := 30000,
   monthsThrough := 6,timingAndClassificationVerified := true}

def softwareDeferral (term : Nat) : ResearchOutlay :=
  {softwareOutlay .puertoRicoOrPossession with
    amortizeFromBenefit := some term,deferrableCapitalOutlay := true,timelyAdheredOrAuthorizedChange := true}

theorem software_recovery_territories :
    researchRecovery (softwareOutlay .puertoRicoOrPossession) = some ⟨0,30000,0⟩ ∧
    researchRecovery {softwareOutlay .foreign with disposed := some ⟨2025,5,13⟩} = some ⟨0,1000,29000⟩ ∧
    researchRecovery (softwareDeferral 60) = some ⟨0,3000,27000⟩ ∧
    researchRecovery (softwareDeferral 59) = none := by decide +kernel

def retroClaim (over day : Nat) : RetroResearch :=
  ⟨AnnualTaxLaw.size2025 over,false,⟨2026,7,day⟩,true⟩

theorem corrected_filing_deadline :
    canAmendResearch (retroClaim 0 6) = true ∧
    canAmendResearch (retroClaim 1 6) = false ∧
    canAmendResearch (retroClaim 0 7) = false ∧
    researchRecovery {softwareOutlay .california with
      spendingYear := 2023, deductionYear := 2023, retroactive := some (retroClaim 0 6)} =
        some ⟨0,30000,0⟩ := by decide +kernel

end TaxLaw.BusinessCreditsLaw
