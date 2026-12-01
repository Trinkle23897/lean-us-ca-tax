import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumInvestor
import TaxLaw.CheckFederalMinimumCompany

namespace TaxLaw.CheckFederalMinimum
open Lean StatutoryCheck

inductive Facts where
  | personOrFiduciary (x : CheckFederalMinimumReturn.Facts)
  | company (x : CheckFederalMinimumCompany.Facts)
  | directStockSale (x : CheckFederalMinimumInvestor.Facts)
  | partnershipConduit | grantorPortionAttributedToOwner
  deriving Repr, ToJson, FromJson

inductive Result where
  | individual (tax : CheckFederalMinimumIndividual.Assessment)
  | corporate (tax : CheckFederalMinimumCompany.Assessment)
  | investor (tax : CheckFederalMinimumInvestor.Total)
  deriving Repr, DecidableEq, ToJson

def includeResult {α : Type} (wrap : α → Result) : Outcome α → Outcome Result
  | .outside => .outside
  | .needs why => .needs why
  | .ordinary a => .ordinary (wrap a)
  | .special a => .special (wrap a)

def run : Facts → Outcome Result
  | .personOrFiduciary q => includeResult .individual (CheckFederalMinimumIndividual.run q)
  | .company q => includeResult .corporate (CheckFederalMinimumCompany.run q)
  | .directStockSale q => includeResult .investor (CheckFederalMinimumInvestor.run q)
  | .partnershipConduit | .grantorPortionAttributedToOwner => .outside

def law : Facts → Outcome Result → Prop
  | .personOrFiduciary q,y =>
    ∃ a, CheckFederalMinimumIndividual.law q a ∧ y = includeResult .individual a
  | .company q,y =>
    ∃ a, CheckFederalMinimumCompany.law q a ∧ y = includeResult .corporate a
  | .directStockSale q,y =>
    ∃ a, CheckFederalMinimumInvestor.law q a ∧ y = includeResult .investor a
  | .partnershipConduit,y | .grantorPortionAttributedToOwner,y => y = .outside

theorem agrees (q : Facts) (y : Outcome Result) : run q = y ↔ law q y := by
  cases q <;> simp [run,law,← CheckFederalMinimumIndividual.agrees,← CheckFederalMinimumCompany.agrees,
    ← CheckFederalMinimumInvestor.agrees,eq_comm]

def minimum := rule law run agrees (.directStockSale ⟨CheckFederalOwnerSale.investor,0,{}⟩)

end TaxLaw.CheckFederalMinimum
