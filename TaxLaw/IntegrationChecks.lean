import TaxLaw.Return
import TaxLaw.CompanyChecks
import TaxLaw.Households

namespace TaxLaw.Cases
open Home Payments PassThrough
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Service predates acquisition. No federal election to suspend the
    five-year clock, no earlier use, no other partial-exclusion ground. -/
def principalDwelling : Home.Sale :=
  { sold := ⟨2025,7,1⟩, acquired := ⟨2024,1,1⟩,
    acquiredIn1031 := false, optedOut := false, expatriate877 := false, ownedInWindow := 18,
    head := ⟨18,18,false,0,36,6,.none⟩, spouse := none, surviving := none,
    periods := ⟨547,0,0,0,0⟩, grossProceeds := 610000, sellingExpenses := 10000,
    federal := ⟨300000,0⟩, state := ⟨300000,0⟩ }

def house : Return := {income := baseline, residenceSale := some principalDwelling}
def relocation : Return := {house with residenceSale := some {principalDwelling with
  head := {principalDwelling.head with reason := .employment, peaceCorpsInFiveYears := 0}}}

def careFacility : Home.Sale := {principalDwelling with
  acquired := ⟨2023,7,1⟩, ownedInWindow := 24, head := ⟨12,12,true,12,30,0,.none⟩,
  periods := ⟨731,365,365,0,0⟩, federal := ⟨300000,70000⟩, state := ⟨300000,70000⟩ }

def sBusiness : SoleBusiness :=
  { validSElection := true, activeDomesticEligibleOneOwnerOneClass := true, corporateActivity := regularCA,
    profitBeforeEntityStateTaxes := 100000, memberElects := true, permittedOrRequiredCombined := false,
    timelyOriginalReturnElection := true, priorPte := 5000, timelyJunePayment := 2500,
    deductibleFranchiseTaxPaid := 1500, deductiblePtePaid := 9300, includesAllGrossReceipts := 280000,
    wageLimitationBasis := 40000, qualifiedPropertyBasis := 9000, specifiedService := false }

def shareholder : Return := { income := baseline, business := some sBusiness }
def lowWages : Personal.Input :=
  {baseline with base := {baseline.base with household := {baseline.base.household with wages := 20000}}}

def onTime : Prepaid :=
  ⟨⟨none,5000,⟨2000,2000,2000,2000⟩,0⟩, ⟨none,0,⟨1500,2000,0,1500⟩,0⟩,0⟩
def latePay : Prepaid :=
  ⟨onTime.federal, {onTime.california with timely := ⟨0,0,0,5000⟩},0⟩

def mix : List (String × Return) :=
  [("home-peace", house), ("home-relocation", relocation),
   ("home-care", {income := baseline, residenceSale := some careFacility}),
   ("s-owner",shareholder), ("s-owner-carry", {shareholder with income := lowWages}),
   ("s-owner-home", {shareholder with residenceSale := some principalDwelling}),
   ("estimates",{income := baseline, payments := some onTime}),
   ("estimates-late",{income := baseline, payments := some latePay})]

def filed (r : Return) := (file r).toOption

theorem home_divergence :
    (filed house).map (fun r => (r.owner.federal.line.agi,r.owner.california.worldAGI)) =
      some (400000,150000) ∧
    (filed relocation).map (fun r => (r.owner.federal.line.agi,r.owner.california.worldAGI)) =
      some (212500,212500) := by decide +kernel

theorem depreciation_survives :
    (filed {income := baseline, residenceSale := some careFacility}).map
      (fun r => (r.owner.federal.line.agi,r.owner.california.worldAGI)) = some (170000,170000) :=
  by decide +kernel

theorem pte_passes_once :
    (filed shareholder).map (fun r =>
      (r.owner.federal.line.agi,r.owner.california.worldAGI,r.owner.california.creditsUsed.pte,r.unusedPte2025)) =
      some (189200,200000,9300,some 0) ∧
    (filed {shareholder with business := some {sBusiness with timelyJunePayment := 2499}}).isNone :=
  by decide +kernel

theorem mixed_entities :
    elective ⟨.partnership,true,true,false,false,
      [⟨.individual,true,90000,10000⟩,⟨.individual,false,50000,0⟩,⟨.partnership,true,40000,0⟩,
       ⟨.individual,true,-30000,0⟩],true,0,1000⟩ = some 9300 := by decide +kernel

theorem high_income_cutover :
    let prior : Deposits := ⟨some ⟨true,true,true,150000,8000,0⟩,0,⟨0,0,0,0⟩,0⟩
    safeCents .california false 999999 95000 prior = 800000 ∧
      safeCents .california false 1000000 95000 prior = 8550000 ∧
      safeCents .federal false 1000000 95000 prior = 800000 := by decide +kernel

def stateAccount (p : Prepaid) :=
  ((filed {income := baseline, payments := some p}).bind (·.settlement)).map Both.california

theorem same_paid_different_timing :
    (stateAccount onTime).map (fun s => (s.balanceDueDollars, s.cumulativeShortfallCents)) =
      some (56,⟨0,0,0,0⟩) ∧
    (stateAccount latePay).map (fun s => (s.balanceDueDollars, s.cumulativeShortfallCents)) =
      some (56,⟨136512,318528,318528,0⟩) := by decide +kernel

end TaxLaw.Cases
