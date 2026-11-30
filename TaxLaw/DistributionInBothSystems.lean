import TaxLaw.DistributionsAndProfits
import TaxLaw.CompanyAndInvestorAmounts
import TaxLaw.Incorporation

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure Conformity where
  corporation : Bool
  federalSection : String
  labels : List String
  path : List String
  verifiedVintage : Option Nat
  otherStateProvisionPrevails : Option Bool
  deriving Repr, FromJson, ToJson
def underSubchapterC (p : Conformity) :=
  (Incorporation.Reference.branch "C" "").contains ⟨p.federalSection,p.labels,p.path⟩
def directException (p : Conformity) :=
  p.corporation &&
  ((p.federalSection == "306" && p.labels.take 1 == ["f"]) ||
   (p.federalSection == "312" && p.labels.take 4 == ["k","3","B","ii"]))
def importRule2025 (p : Conformity) : Option Bool :=
  if !underSubchapterC p || directException p || p.otherStateProvisionPrevails == some true then some false
  else if p.verifiedVintage == Incorporation.specified 2025 false && p.otherStateProvisionPrevails == some false
    then some true else none
def ordinaryAdoption (firm : Bool) : Conformity :=
  ⟨firm,if firm then "311" else "301",["a"],["Subtitle A","CHAPTER 1","Subchapter C","PART I"],
    some 20250101,some false⟩
theorem specific_state_overrides :
    importRule2025 (ordinaryAdoption true) = some true ∧
    importRule2025 {ordinaryAdoption true with federalSection := "312", labels := ["k","3","B","ii"]} = some false ∧
    importRule2025 {ordinaryAdoption true with federalSection := "306", labels := ["f"]} = some false ∧
    importRule2025 {ordinaryAdoption false with otherStateProvisionPrevails := none} = none :=
  by decide +kernel
inductive AdoptionCase where
  | individual17321 (p : Conformity)
  | company24451 (p : Conformity)
  deriving Repr, FromJson, ToJson
def adoptionRows (p : Conformity) (firm : Bool) : List Finding :=
  let covered := p.corporation == firm && underSubchapterC p
  [[clause (covered ∧ (importRule2025 p).isSome) (importRule2025 p = some false)
      (.instruction "Apply this subchapter C provision at the California conformity date."),
    clause (covered ∧ importRule2025 p = some false) False (.instruction "Apply the specific California provision."),
    clause (covered ∧ (importRule2025 p).isNone) False (.review "Establish vintage, address and priority of California provisions.")]]
def payoutConformityPlan : AdoptionCase → Plan Effect
  | .individual17321 p => ⟨"17321",adoptionRows p false⟩
  | .company24451 p => ⟨"24451",adoptionRows p true⟩
abbrev payoutAdoptionRule := readPlan payoutConformityPlan
theorem payoutAdoption_cases (k : String) (q : AdoptionCase) (v : Judgments Effect) :
    resolve (payoutAdoptionRule k) q = some v ↔ permits (payoutAdoptionRule k) q v :=
  prescribed_effect _ _ _

-- Compute the adjustment previously entered as a single number in
-- Payout.Outflow. Its scope restrictions still apply. E&P here is
-- before both actual corporate taxes and the distribution itself.
structure ClosingAccounts where
  payment : Payout.Outflow
  federal : EarningsYear
  california : EarningsYear
  bothBasesAndStateOverridesChecked : Bool
  deriving Repr, FromJson, ToJson
def recomputeProfits (p : ClosingAccounts) : Payout.Outflow :=
  let x := p.payment
  let b := x.company.operatingProfit
  {x with
    us := {x.us with adjustmentFromOperationsBeforeGainAndTaxes := earningsBeforePayout p.federal false - b}
    state := {x.state with adjustmentFromOperationsBeforeGainAndTaxes := earningsBeforePayout p.california true - b}}
def yearEndTaxes (p : ClosingAccounts) : Option Payout.Pair := do
  guard (p.bothBasesAndStateOverridesChecked && validEarningsYear p.federal && validEarningsYear p.california &&
    p.federal.opens.stamp == 20250101 && p.california.opens.stamp == 20250101 &&
    p.federal.monthCount == 12 && p.california.monthCount == 12 &&
    !p.federal.reit && !p.california.reit && !p.federal.foreignIssuer && !p.california.foreignIssuer)
  (Payout.distribute (recomputeProfits p)).toOption
structure TwoClosingReturns where
  federal : Payout.Roll
  state : Payout.Roll
  preferential : Nat
  company : CompanyTaxes
  owner : InvestorTaxes
  deriving DecidableEq, Repr, ToJson
def closingLines (r : Payout.Pair) : TwoClosingReturns :=
  ⟨r.federal,r.state,r.preferential,companyTaxLines r.company,investorTaxLines r.owner⟩
def closingTaxRule (k : String) (q : ClosingAccounts) : Option (Resolution TwoClosingReturns) :=
  if ["US:311","US:312","US:316","17321","24451"].contains k then
    (yearEndTaxes q).map fun r => .onlyWhen true (closingLines r) (closingLines r) else none
theorem closingTax_cases (k : String) (q : ClosingAccounts) (v : TwoClosingReturns) :
    resolve (closingTaxRule k) q = some v ↔ permits (closingTaxRule k) q v :=
  prescribed_effect _ _ _
theorem replaces_prior_adjustments (p : ClosingAccounts) :
    let q := recomputeProfits p
    q.company.operatingProfit+q.us.adjustmentFromOperationsBeforeGainAndTaxes = earningsBeforePayout p.federal false ∧
    q.company.operatingProfit+q.state.adjustmentFromOperationsBeforeGainAndTaxes = earningsBeforePayout p.california true :=
  by
    simp only [recomputeProfits]
    omega
def splitBases : ClosingAccounts :=
  let original := Payout.deliver 60000 30000
  let report := {original with
    us := {original.us with issuerBasisEP := 80000}
    state := {original.state with issuerBasisTax := 70000,issuerBasisEP := 90000}}
  let y : EarningsYear :=
    {opens := ⟨2025,1,1⟩,monthCount := 12,grossEverywhere := 280000,grossUSA := 280000,
     beforeTheseEntries := 110000,expenses179 := [⟨10000,0,false,true⟩]}
  ⟨report,y,y,true⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 120000 in
theorem actual_taxes_then_profit :
    (yearEndTaxes splitBases).map (fun r =>
      (r.company.california.tax,r.company.federal.netTax,r.federal.investor.dividend,r.state.investor.dividend,
       r.federal.investor.taxableGain,r.state.investor.taxableGain)) =
      some (11492,26987,89521,79521,24479,29479) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
