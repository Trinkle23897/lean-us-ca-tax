import TaxLaw.ExpandedLifeReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers (Sales Acquisition Amortized)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive OtherPolicyExclusion where
  | flight | qualifyingForeign | medicalSavings | healthSavings | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure AcquisitionDetails where
  immediateSamePolicy808e : Nat := 0
  excludedSimilarDeemedPremiums : Nat := 0
  premiumsFromPastDividendAccumulations : Nat := 0
  cededOutsideUSAndSubpartF : Nat := 0
  exclusion : OtherPolicyExclusion := .none
  reinsuranceOfUnderlying : Bool := false
  deriving Repr, ToJson, FromJson
def adjustedContractClass (s : Sales) (a : AcquisitionDetails) : Option Sales :=
  let excluded := a.immediateSamePolicy808e+a.excludedSimilarDeemedPremiums
  if excluded + a.premiumsFromPastDividendAccumulations ≤ s.gross803 &&
    a.cededOutsideUSAndSubpartF ≤ s.returnAndReinsurance848 &&
    (a.exclusion != .none) == s.flightQualifiedForeignMSAorHSA then
    some {s with gross803 := s.gross803-excluded,
                 returnAndReinsurance848 := s.returnAndReinsurance848-a.cededOutsideUSAndSubpartF}
  else none

def adjustedClasses (basis : Acquisition) (details : List AcquisitionDetails) : Option Acquisition := do
  guard (basis.premiumClasses.length == details.length)
  let result ← (basis.premiumClasses.zip details).mapM (fun (s,d) => adjustedContractClass s d)
  return {basis with premiumClasses := result}
theorem accumulated_dividends_stay_in_premiums (s r : Sales) (a : AcquisitionDetails)
    (ok : adjustedContractClass s a = some r) :
    r.gross803 + a.immediateSamePolicy808e + a.excludedSimilarDeemedPremiums = s.gross803 ∧
    a.premiumsFromPastDividendAccumulations ≤ r.gross803 ∧
    r.returnAndReinsurance848 + a.cededOutsideUSAndSubpartF = s.returnAndReinsurance848 := by
  simp only [adjustedContractClass] at ok
  split at ok
  next valid =>
    simp at valid
    cases ok
    dsimp
    omega
  next invalid => contradiction

-- In the annual entry the original §803 ledger totals include
-- reinvestments. Supply their distribution across actual policy
-- classes. The resulting premiums are net before entering lifeTax.
structure AllocatedLife where
  gross : DomesticLifeYear
  immediateSameContractByClass : List Nat
  deriving Repr, ToJson, FromJson
def allocateReinvestments (x : AllocatedLife) : Option DomesticLifeYear := do
  let q := x.gross.beforeSpecialDeductions
  let b := q.lifeBook
  let a := q.acquisitionBeforeState
  let ys := x.immediateSameContractByClass
  let rows := a.premiumClasses.zip ys
  guard (a.premiumClasses.length == ys.length && ys.sum == Insurers.returnedAsPremium b.benefits &&
    (a.premiumClasses.map Sales.gross803).sum == Insurers.allConsideration b &&
    rows.all (fun (s,y) => y ≤ s.gross803))
  let premiumClasses := rows.map fun (s,y) => {s with gross803 := s.gross803-y}
  let adjusted := {q with acquisitionBeforeState := {a with premiumClasses}}
  return {x.gross with beforeSpecialDeductions := adjusted}
def reportWithAllocation (x : AllocatedLife) := (allocateReinvestments x).bind lifeYearTax
def policyAcquisitionYearRule (k : String) (x : AllocatedLife) : Option (Resolution DomesticLifeBill) :=
  if ["US:801","US:803","US:805","US:808","US:843","US:848"].contains k then
    (reportWithAllocation x).map (fun r => .onlyWhen true r r) else none
theorem policyAcquisitionYear_cases (k : String) (x : AllocatedLife) (r : DomesticLifeBill) :
    resolve (policyAcquisitionYearRule k) x = some r ↔ permits (policyAcquisitionYearRule k) x r :=
  prescribed_effect _ _ _

def reinvestedByClass (life : Nat) : AllocatedLife := ⟨life2025,[life,10000-life,0]⟩
def acquisitionLines (life : Nat) :=
  (reportWithAllocation (reinvestedByClass life)).map fun r =>
    (r.statement.grossIncomeCents,r.statement.acquisition.capitalizedCents,r.statement.federalCents)
set_option maxRecDepth 60000 in
theorem reinvestment_changes_capitalization_by_class :
    reportWithAllocation (reinvestedByClass 10000) = lifeYearTax life2025 ∧
    acquisitionLines 10000 = some (206500000,11437000,4808328) ∧
    acquisitionLines 0 = some (206500000,11508100,4821766) ∧
    acquisitionLines 10001 = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
