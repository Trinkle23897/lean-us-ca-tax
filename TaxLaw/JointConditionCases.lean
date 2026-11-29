import TaxLaw.FuelUse
namespace TaxLaw.JointConditionCases
open Lean

inductive Task where
  | consequence (facts : JointCondition.Query)
  | careExpenses (facts : JointCondition.CareFile)
  | foreignDependent (facts : JointCondition.Only3568)
  | vetContinuity (facts : JointCondition.ExistingClaim)
  | survivingInterests (facts : JointCondition.EstateGift)
  | marineExemption (facts : JointCondition.MarineSale)
  | fuelCertificate (facts : JointCondition.ManufacturerTax)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | consequence (r : JointCondition.Answer)
  | careExpenses (r : JointCondition.CareOutcome)
  | foreignDependent (r : JointCondition.Claimed3568)
  | vetContinuity (r : JointCondition.VeteranBill)
  | survivingInterests (r : JointCondition.EstateAmount)
  | marineExemption (r : JointCondition.MarineQuote)
  | fuelCertificate (r : JointCondition.CertificateResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .consequence q => toJson q
    | .careExpenses q => toJson q
    | .foreignDependent q => toJson q
    | .vetContinuity q => toJson q
    | .survivingInterests q => toJson q
    | .marineExemption q => toJson q
    | .fuelCertificate q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .consequence x => return .consequence (← JointCondition.readClause x)
  | .careExpenses x => return .careExpenses (← JointCondition.taxCare x)
  | .foreignDependent x => return .foreignDependent (← JointCondition.e3568 x)
  | .vetContinuity x => return .vetContinuity (← JointCondition.veteranBill x)
  | .survivingInterests x => return .survivingInterests (← JointCondition.evaluateEstate x)
  | .marineExemption x => return .marineExemption (← JointCondition.resolveBoat x)
  | .fuelCertificate x => return .fuelCertificate (← JointCondition.certificate x)
end TaxLaw.JointConditionCases
