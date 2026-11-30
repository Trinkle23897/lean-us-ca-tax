import TaxLaw.DesignatedEmployerAndEmergencyBalances
import TaxLaw.ShelteredAnnuityContributions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure TraditionalEmployerPayment where
  movement : EmployeeRollover
  federallyTaxableBeforeRollover : Nat
  additionalYear : Nat
  certifiedDisallowanceUnderListedSections : Nat
  alreadyRecovered : Nat
  deriving Repr, FromJson, ToJson

structure JointDistributionIncome where
  rolled : Nat
  federalIncluded : Nat
  california : Pension.Recovery
  deriving Repr, ToJson, DecidableEq

def jointEmployerDistribution (x : TraditionalEmployerPayment) : Option JointDistributionIncome := do
  let r := x.movement
  guard (!r.destinationRoth && !r.designatedRothSource && r.saleProceeds.isNone &&
    r.pretaxEligible ≤ x.federallyTaxableBeforeRollover && x.federallyTaxableBeforeRollover ≤ r.move.gross &&
    x.alreadyRecovered ≤ x.certifiedDisallowanceUnderListedSections && x.additionalYear < 1987)
  let moved ← transferFromEmployer r
  let included := x.federallyTaxableBeforeRollover-min moved r.pretaxEligible
  let state := Pension.extra
    ⟨x.additionalYear,x.certifiedDisallowanceUnderListedSections,x.alreadyRecovered,included⟩
  return ⟨moved,included,state⟩

def employerBasisReturns (k : String) (x : TraditionalEmployerPayment) :
    Option (Resolution JointDistributionIncome) := do
  let employee := x.movement.move.origin == .employee
  let annuity := x.movement.move.origin == .annuity403b
  guard ((employee && ["US:402","17504"].contains k) || (annuity && ["US:403","17506"].contains k))
  let y ← jointEmployerDistribution x
  return .onlyWhen true y y

theorem employerBasisReturns_cases (k : String) (x : TraditionalEmployerPayment) (y : JointDistributionIncome) :
    resolve (employerBasisReturns k) x = some y ↔ permits (employerBasisReturns k) x y :=
  prescribed_effect _ _ _

def carryOldPlanCost (ann : Bool) (deposit : Nat) : TraditionalEmployerPayment :=
  let r := employerSplitBasis false
  let move := {r.move with origin := if ann then .annuity403b else .employee, deposited := deposit}
  ⟨{r with move},7500,1986,5000,1400⟩

theorem employer_rollover_preserves_unused_old_basis :
    jointEmployerDistribution (carryOldPlanCost true 6000) = some ⟨6000,1500,⟨0,1500,2100⟩⟩ ∧
    jointEmployerDistribution (carryOldPlanCost false 2000) = some ⟨2000,5500,⟨1900,3600,0⟩⟩ :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
