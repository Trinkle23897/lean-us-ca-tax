import TaxLaw.ExpatriatedEntity
namespace TaxLaw.ExaminationCases
open Lean

inductive Task where
  | contactsTPC (facts : Examination.Inquiry)
  | softwareDemand (facts : Examination.Custody)
  | examSummons (facts : Examination.RequiredRecords)
  | termRemainder (facts : Examination.EstateRemainder)
  | familyInterest (facts : Examination.Lender)
  | entityInversion (facts : Examination.Acquisition)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | contactsTPC (r : Examination.Contacts)
  | softwareDemand (r : Examination.Access)
  | examSummons (r : Examination.SummonsResult)
  | termRemainder (r : Examination.Remainder)
  | familyInterest (r : Examination.ImputedReturn)
  | entityInversion (r : Examination.EntityEffect)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .contactsTPC q => toJson q
    | .softwareDemand q => toJson q
    | .examSummons q => toJson q
    | .termRemainder q => toJson q
    | .familyInterest q => toJson q
    | .entityInversion q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .contactsTPC x => return .contactsTPC (← Examination.contacts x)
  | .softwareDemand x => return .softwareDemand (← Examination.records x)
  | .examSummons x => return .examSummons (← Examination.enforce x)
  | .termRemainder x => return .termRemainder (← Examination.remainder x)
  | .familyInterest x => return .familyInterest (← Examination.familyReturn x)
  | .entityInversion x => return .entityInversion (← Examination.organization x)
end TaxLaw.ExaminationCases
