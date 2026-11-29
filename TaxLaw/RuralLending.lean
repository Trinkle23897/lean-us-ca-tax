import TaxLaw.SourceReading
import TaxLaw.CompanyChecks

namespace TaxLaw.Lender
open SourceReading Lean

inductive Kind
  | insuredBank | regulatedInsurer | domesticBankHoldingSubsidiary
  | domesticInsuranceHoldingSubsidiary | farmerMac | other
  deriving DecidableEq, Repr, FromJson, ToJson
inductive Use
  | substantiallyAgricultural | substantiallyFishingOrProcessing | aquaculture | other
  deriving DecidableEq, Repr, FromJson, ToJson

/-- One par loan, uniform accrual period. FMV under Notice 2025-71.
    'oldDebtRefinanced' includes prior rounds of pre-7/5/25 refinancing. -/
structure Loan where
  kind : Kind
  whollyOwnedDomesticOrganizedAndPrincipalPlace : Bool
  useAtAccrual : Use
  issue : Date
  principal : Nat
  oldDebtRefinanced : Nat
  eligibleCollateralFMV : Nat
  atAccrualSecuredInStateOrPossession : Bool
  specifiedForeignBorrower : Bool
  takeSafeHarbor : Bool
  interestReceived : Nat
  deriving Repr, FromJson, ToJson

def lender (x : Loan) : Bool :=
  match x.kind with
  | .insuredBank | .regulatedInsurer => true
  | .domesticBankHoldingSubsidiary | .domesticInsuranceHoldingSubsidiary =>
    x.whollyOwnedDomesticOrganizedAndPrincipalPlace
  | .farmerMac => x.useAtAccrual == .substantiallyAgricultural
  | .other => false

def applies (x : Loan) :=
  lender x && x.issue.valid && x.issue.stamp > 20250704 && x.useAtAccrual != .other &&
    x.atAccrualSecuredInStateOrPossession && !x.specifiedForeignBorrower

def backed (x : Loan) :=
  if x.takeSafeHarbor && 5*x.eligibleCollateralFMV ≥ 4*x.principal then x.principal
  else min x.eligibleCollateralFMV x.principal

/-- The combination of partial security and partial refinancing
    requires a specific allocation not supplied here. -/
def resolved (x : Loan) :=
  x.principal > 0 && x.oldDebtRefinanced ≤ x.principal &&
  (!applies x || x.oldDebtRefinanced == 0 || x.oldDebtRefinanced == x.principal || backed x == x.principal)

def qualified (x : Loan) :=
  if applies x then min (backed x) (x.principal-x.oldDebtRefinanced) else 0

theorem refinance_ceiling (x : Loan) : qualified x ≤ x.principal - x.oldDebtRefinanced := by
  unfold qualified; split <;> omega

theorem collateral (x : Loan) (r : x.takeSafeHarbor = true) :
    (5*x.eligibleCollateralFMV ≥ 4*x.principal → backed x = x.principal) ∧
    (5*x.eligibleCollateralFMV < 4*x.principal → backed x = x.eligibleCollateralFMV) := by
  simp only [backed,r,Bool.true_and,decide_eq_true_eq]; split <;> omega

/-- No rounding until return. §265 uses one quarter for attributable
    debt interest, adjusted basis and the specified indebtedness. -/
structure Allocation where
  qualifiedPrincipal : Nat
  excludeNumerator : Nat
  denominator : Nat
  section265PerHundredOnQualified : Nat
  deriving Repr, ToJson, DecidableEq

def allocation (x : Loan) : Allocation :=
  ⟨qualified x, x.interestReceived * qualified x, 4*x.principal,25⟩

theorem at_most_quarter (x : Loan) :
    4*(allocation x).excludeNumerator ≤ x.interestReceived * (allocation x).denominator := by
  have h := refinance_ceiling x
  have p : qualified x ≤ x.principal := by omega
  have m := Nat.mul_le_mul_left (x.interestReceived*4) p
  simpa [allocation,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using m

def rural : Article "US:139L" :=
  ⟨direct (fun x => resolved x && applies x) allocation⟩

structure Bank where
  both : Corp.Corporation2025
  loan : Loan
  parLoanUniformStatusNoticeMethodAndFullInterestInBase : Bool
  financingAndBookAdjustmentsSeparatelyReviewed : Bool
  additionalFederal265Disallowance : Nat
  deriving Repr, ToJson, FromJson

structure Result where
  breakdown : Allocation
  federalExclusion : Nat
  californiaExclusion : Nat
  both : Corp.Both
  deriving Repr, ToJson

def calculate (x : Bank) : Except String Result := do
  let b := x.both
  let l := x.loan
  let .allHere := b.state.apportionment | throw "Review multistate bank allocation"
  if !(resolved l) || !l.issue.valid || l.issue.year > 2025 ||
      l.kind != .insuredBank || !b.state.bankOrFinancial ||
      !x.parLoanUniformStatusNoticeMethodAndFullInterestInBase ||
      !x.financingAndBookAdjustmentsSeparatelyReviewed ||
      (qualified l == 0 && x.additionalFederal265Disallowance != 0) then
    throw "Review lender, valuation, par issuance, accrual, financing and AMT"
  let a := allocation l
  let us := (a.excludeNumerator + a.denominator/2) / a.denominator
  let c ← Corp.calculate {b with
    federalAdjustment := b.federalAdjustment + x.additionalFederal265Disallowance - us}
  return ⟨a,us,0,c⟩

def crop (value : Nat) (old := 0) : Bank :=
  let c := Cases.company
  let l : Loan := ⟨.insuredBank,false,.substantiallyAgricultural,⟨2025,7,5⟩,
    1000000,old,value,true,false,true,24000⟩
  ⟨{c with state := {c.state with bankOrFinancial := true}},l,true,true,0⟩

end TaxLaw.Lender
