import TaxLaw.SurtaxLedger
import TaxLaw.KinChecks

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open TaxCode.Individual (Filing)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)

inductive AssessmentIssue where
  | two (x : FilingEvidence)
  | separatePartner (x : FilingEvidence)
  | californiaHead (x : FilingEvidence) (otherwiseProvided : Bool)
  | californiaSurvivor (x : FilingEvidence)
  | californiaRates (x : StateRateProof)
  | levyIncome (x : Assess.LocalCharge)
  | halfMarried (x : Assess.JointAmount)
  | taxedInvestments (x : InvestmentFacts)
  | millionSurtax (x : Imposition.StateTax)
  | table3 (x : TableReading.Facts)
  | table17048 (x : TableReading.Facts)
  deriving Repr, ToJson, FromJson

def statusAndRatesPlan : AssessmentIssue → Plan Effect
  | .two x => ⟨"US:2",widowRows x ++ headRows x⟩
  | .separatePartner x => statusProgram x
  | .californiaHead x other =>
    ⟨"17042",[taxUnless (filingKnown x && (statusesFor x).householdHead) other "Head of household under adopted §2(b)." ++
      taxUnless (filingKnown x && Definitions.apartB (matchStatus x)) other "Apply the separate-household rule under adopted §2(c)." ++
      missingEstimate (!filingKnown x || other) "Check state-specific dependencies and contrary provisions."]⟩
  | .californiaSurvivor x =>
    ⟨"17046",[taxLine (filingKnown x && (statusesFor x).surviving) "Surviving spouse under §2(a)." ++
      missingEstimate (!filingKnown x) "Confirm household and dependency facts under applicable state law."]⟩
  | .californiaRates q => stateRatePlan q
  | .levyIncome q => localLevyPlan q
  | .halfMarried q => jointRatePlan q
  | .taxedInvestments q => investmentPlan q
  | .millionSurtax q => stateHealthPlan q
  | .table3 q => federalTablePlan q
  | .table17048 q => stateTablePlan q

def statusAndRatesRule := readPlan statusAndRatesPlan
theorem statusAndRates_cases (k : String) (q : AssessmentIssue) (v : Judgments Effect) :
    resolve (statusAndRatesRule k) q = some v ↔ permits (statusAndRatesRule k) q v :=
  prescribed_effect _ _ _

def atTableEnd : TableReading.Facts := ⟨{},.single,100000,true,false⟩

/-- Domestic unmarried residents other than registered partners. Derive
    roles for this family from days, age and support. The calculation
    validates all dependency, date of birth, filing and election inputs again. -/
structure UnmarriedReturn where
  income : Personal.Input
  fullYearAndNoRDPOrFilingOverride : Bool
  deriving Repr, ToJson, FromJson

def individualFiling (k : Kin.HouseholdFacts) : Option Filing := do
  guard (k.verifiedDomesticFacts && k.marital != .married && k.jointSpouseBorn.isNone)
  let qs ← (k.candidates.mapM (Kin.review k.headBorn.stamp k.agiForCompetition)).toOption
  return if Kin.filingAllowed k qs .qss then .qss
         else if Kin.filingAllowed k qs .hoh then .hoh else .single

structure IncomeComparison where
  filing : Filing
  federalTaxable : Int
  stateTaxable : Int
  netInvestmentTax : Int
  stateSurtax : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr, ToJson, DecidableEq

def determineAndFile (r : UnmarriedReturn) : Option IncomeComparison := do
  let x := r.income
  guard (r.fullYearAndNoRDPOrFilingOverride && x.base.california.residence.source?.isNone &&
    x.base.household.spouse.isNone)
  let k ← x.kin
  let f ← individualFiling k
  let b := {x.base with household := {x.base.household with filing := f}}
  let p ← (Personal.calculate {x with base := b}).toOption
  return ⟨f,p.federal.line.taxableIncome,p.california.source.taxable,
          p.federal.line.niit,p.california.behavioralHealthTax,
          p.federal.line.netTax,p.california.netTax,p.netTax⟩

def derivedFilingRule (k : String) (r : UnmarriedReturn) : Option (Resolution IncomeComparison) := do
  guard (["US:1","US:2","US:3","US:1411","17041","17042","17043","17045","17046","17048"].contains k)
  let v ← determineAndFile r
  return .onlyWhen true v v

theorem derivedFiling_cases (k : String) (r : UnmarriedReturn) (v : IncomeComparison) :
    resolve (derivedFilingRule k) r = some v ↔ permits (derivedFilingRule k) r v :=
  prescribed_effect _ _ _

def familyWithGains (days cost : Nat) : UnmarriedReturn :=
  let c := {Cases.daughter with livedTogetherUS := days, livedTogetherCA := days}
  let facts := {Cases.familyFacts c with home := ⟨12000,cost⟩, marital := .widowedNotRemarried 2024 true}
  let factsOnReturn := Cases.derived .single facts
  let h := {factsOnReturn.base.household with wages := 85000, longTermGains := 155000}
  let state := {factsOnReturn.base.california with claims := {}}
  let b := {factsOnReturn.base with household := h, california := state}
  ⟨{factsOnReturn with base := b}, true⟩

def statusSummary (days paid : Nat) :=
  (determineAndFile (familyWithGains days paid)).map fun v =>
    (v.filing,v.netInvestmentTax,v.federalTax,v.stateTax)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem year_and_cost_change_both_returns :
    statusSummary 365 6001 = some (.qss,0,22516,13355) ∧
    statusSummary 364 6001 = some (.hoh,1520,31089,15041) ∧
    statusSummary 365 6000 = some (.single,1520,34725,17600) := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
