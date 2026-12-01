import TaxLaw.CheckAlternatives
import TaxLaw.EndowmentTax

namespace TaxLaw.CheckFederalEntityChanges
open Lean StatutoryCheck

structure Housing where
  statePopulation : Nat
  buildingAndLandBasis : Nat
  fundedWithQualifyingExemptObligations : Nat
  deriving Repr, ToJson, FromJson

def housing (x : Housing) : Outcome (Nat × Bool) :=
  if x.buildingAndLandBasis == 0 then .needs "Positive aggregate basis"
  else .ordinary (max 3455000 (3*x.statePopulation),
    decide (2*x.fundedWithQualifyingExemptObligations ≥ x.buildingAndLandBasis))

def housingLaw (x : Housing) (y : Outcome (Nat × Bool)) :=
  if x.buildingAndLandBasis > 0 then
    let general := x.statePopulation*3
    let required := (x.buildingAndLandBasis+1)/2
    y = .ordinary (general+(3455000-general), decide (required ≤ x.fundedWithQualifyingExemptObligations))
  else y = .needs "Positive aggregate basis"

theorem housing_agrees (x : Housing) (y : Outcome (Nat × Bool)) :
    housing x = y ↔ housingLaw x y := by
  have h : (2*x.fundedWithQualifyingExemptObligations ≥ x.buildingAndLandBasis) =
      ((x.buildingAndLandBasis+1)/2 ≤ x.fundedWithQualifyingExemptObligations) := by apply propext; omega
  simp [housing,housingLaw,h]; grind

def housingRule := rule housingLaw housing housing_agrees ⟨3000000,3000000,750000⟩

structure NewMarkets where
  originalIssueDollars : Nat
  anniversaryIn2025 : Nat
  ownsOnDate : Bool
  deriving Repr, ToJson, FromJson

def newMarkets (x : NewMarkets) : Outcome (Nat × Nat) :=
  let percent := if !x.ownsOnDate || x.anniversaryIn2025 > 6 then 0 else if x.anniversaryIn2025 < 3 then 5 else 6
  .ordinary (5000000000, x.originalIssueDollars*percent)

def newMarketsLaw (x : NewMarkets) (y : Outcome (Nat × Nat)) :=
  if x.ownsOnDate ∧ x.anniversaryIn2025 ≤ 6 then
    if x.anniversaryIn2025 ≥ 3 then y = .ordinary (5000000000,6*x.originalIssueDollars)
    else y = .ordinary (5000000000,5*x.originalIssueDollars)
  else y = .ordinary (5000000000,0)

theorem newMarkets_agrees (x : NewMarkets) (y : Outcome (Nat × Nat)) :
    newMarkets x = y ↔ newMarketsLaw x y := by
  simp [newMarkets,newMarketsLaw]; grind

def newMarketsRule := rule newMarketsLaw newMarkets newMarkets_agrees ⟨100000,3,true⟩

structure Reit where
  securitiesOfTaxableSubsidiaries : Nat
  allAssetValue : Nat
  deriving Repr, ToJson, FromJson

def reit (x : Reit) : Outcome (Bool × Nat) :=
  let cap := x.allAssetValue/5
  .ordinary (decide (x.securitiesOfTaxableSubsidiaries ≤ cap),x.securitiesOfTaxableSubsidiaries-cap)

def reitLaw (x : Reit) (y : Outcome (Bool × Nat)) :=
  y = .ordinary (decide (100*x.securitiesOfTaxableSubsidiaries ≤ 20*x.allAssetValue),
    (5*x.securitiesOfTaxableSubsidiaries + 4 - x.allAssetValue)/5)

theorem reit_agrees (x : Reit) (y : Outcome (Bool × Nat)) :
    reit x = y ↔ reitLaw x y := by
  have h : (100*x.securitiesOfTaxableSubsidiaries ≤ 20*x.allAssetValue) =
      (x.securitiesOfTaxableSubsidiaries ≤ x.allAssetValue/5) := by apply propext; omega
  have d : (5*x.securitiesOfTaxableSubsidiaries + 4 - x.allAssetValue)/5 =
      x.securitiesOfTaxableSubsidiaries-x.allAssetValue/5 := by omega
  simp [reit,reitLaw,h,d,eq_comm]

def reitRule := rule reitLaw reit reit_agrees ⟨2200000,10000000⟩

structure Alaska where
  conducted : California.Date
  quotaProgramExists : Bool
  entityListedAtEnactment : Bool
  specifiedFisheryActivity : Bool
  furthersStatutoryPurpose : Bool
  whollyOwnedRelatedBusinessTransferToParent : Bool
  deriving Repr, ToJson, FromJson

def alaska (x : Alaska) : Outcome (Bool × Bool × Bool) :=
  if !x.conducted.valid || x.conducted.year != 2025 then .needs "2025 activity or transfer"
  else
    let works := x.conducted.stamp ≥ 20250704 && x.quotaProgramExists && x.entityListedAtEnactment &&
      x.specifiedFisheryActivity && x.furthersStatutoryPurpose
    let relief := works && x.whollyOwnedRelatedBusinessTransferToParent
    .ordinary (works,relief,relief)

def alaskaLaw (x : Alaska) (y : Outcome (Bool × Bool × Bool)) :=
  if x.conducted.valid ∧ x.conducted.year = 2025 then
    if x.entityListedAtEnactment ∧ x.specifiedFisheryActivity ∧ x.furthersStatutoryPurpose ∧
        x.quotaProgramExists ∧ x.conducted.stamp > 20250703 then
      y = .ordinary (true,x.whollyOwnedRelatedBusinessTransferToParent,x.whollyOwnedRelatedBusinessTransferToParent)
    else y = .ordinary (false,false,false)
  else y = .needs "2025 activity or transfer"

theorem alaska_agrees (x : Alaska) (y : Outcome (Bool × Bool × Bool)) :
    alaska x = y ↔ alaskaLaw x y := by
  simp [alaska,alaskaLaw]; grind

def alaskaRule := rule alaskaLaw alaska alaska_agrees ⟨⟨2025,7,4⟩,true,true,true,true,true⟩

abbrev College := CharityDuty.School

def college (x : College) : Outcome (Bool × Nat × Bool) :=
  if !CharityDuty.schoolReady x then .needs "Affiliates, assets or student counts"
  else
    let bp := CharityDuty.endowmentBP false x
    .ordinary (bp != 0, bp*x.netInvestmentFor2025, false)

def collegeLaw (x : College) (y : Outcome (Bool × Nat × Bool)) :=
  if CharityDuty.schoolReady x then
    if x.eligiblePrivate ∧ x.tuitionPayingDailyAverage ≥ 500 ∧
      x.coveredAssetsPriorEnd ≥ x.allStudentsAveraged*500000 ∧
      x.tuitionPayingDailyAverage < x.tuitionPayingInUS*2 then
      y = .ordinary (true,x.netInvestmentFor2025*140,false)
    else y = .ordinary (false,0,false)
  else y = .needs "Affiliates, assets or student counts"

theorem college_agrees (x : College) (y : Outcome (Bool × Nat × Bool)) :
    college x = y ↔ collegeLaw x y := by
  let met := x.eligiblePrivate ∧ x.tuitionPayingDailyAverage ≥ 500 ∧
    x.coveredAssetsPriorEnd ≥ x.allStudentsAveraged*500000 ∧
    x.tuitionPayingDailyAverage < x.tuitionPayingInUS*2
  have h : CharityDuty.endowmentBP false x = if met then 140 else 0 := by
    simp [CharityDuty.endowmentBP, met]; grind
  unfold college collegeLaw
  rw [h]
  by_cases m : met <;> simp [m] <;> unfold met at m <;> grind

def collegeRule := rule collegeLaw college college_agrees (CharityDuty.campus 500)

abbrev Executive := CharityDuty.Compensation

def executive (x : Executive) : Outcome (Bool × Nat) :=
  if !CharityDuty.reviewed x then .needs "Remuneration and single separation payment"
  else
    let used := CharityDuty.employee false x
    let base := CharityDuty.wages x - 1000000 + CharityDuty.excessParachute x
    .ordinary (used, if used then base*21 else 0)

def executiveLaw (x : Executive) (y : Outcome (Bool × Nat)) :=
  if CharityDuty.reviewed x then
    if x.applicableOrganizationEmployeeAfter2016 ∧
        (x.coveredEarlierIncludingPredecessor ∨ x.oneOfFiveHighestIn2025) then
      y = .ordinary (true, 21*CharityDuty.excessParachute x + 21*(CharityDuty.wages x - 1000000))
    else y = .ordinary (false,0)
  else y = .needs "Remuneration and single separation payment"

theorem executive_agrees (x : Executive) (y : Outcome (Bool × Nat)) :
    executive x = y ↔ executiveLaw x y := by
  simp [executive,executiveLaw,CharityDuty.employee]; grind

def executiveRule := rule executiveLaw executive executive_agrees (CharityDuty.leaving 600000)

theorem quarter_and_anniversary :
    reit ⟨20,100⟩ = .ordinary (true,0) ∧ reit ⟨21,100⟩ = .ordinary (false,1) ∧
    newMarkets ⟨100,2,true⟩ = .ordinary (5000000000,500) ∧
    newMarkets ⟨100,3,true⟩ = .ordinary (5000000000,600) ∧
    housing ⟨100000,100,49⟩ = .ordinary (3455000,false) ∧
    housing ⟨100000,100,50⟩ = .ordinary (3455000,true) := by decide +kernel

end TaxLaw.CheckFederalEntityChanges
