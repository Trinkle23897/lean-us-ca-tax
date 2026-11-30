import TaxLaw.FranchiseOverpaymentAwards
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomeCreditInterestQuestion where
  | ca19325 (facts : FranchiseDisbursement)
  | ca19340 (facts : FranchiseDisbursement)
  | ca19341 (facts : FranchiseDisbursement)
  | ca19349 (facts : FranchiseDisbursement)
  | ca19391 (facts : FranchiseDisbursement)
  deriving Repr, ToJson, FromJson

def incomeCreditInterestPlan : IncomeCreditInterestQuestion → Plan Effect
  | .ca19325 x => awardExclusionRows "19325" x
  | .ca19340 x => incomeAwardRows "19340" x
  | .ca19341 x => awardExclusionRows "19341" x
  | .ca19349 x => awardExclusionRows "19349" x
  | .ca19391 x => incomeAwardRows "19391" x

abbrev incomeCreditInterestRule := readPlan incomeCreditInterestPlan
theorem incomeCreditInterest_cases (key : String) (x : IncomeCreditInterestQuestion) (v : Judgments Effect) :
    resolve (incomeCreditInterestRule key) x = some v ↔ permits (incomeCreditInterestRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
