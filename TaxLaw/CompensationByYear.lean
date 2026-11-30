import TaxLaw.GrantYearsAndReports

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CompensationFacts where
  | sec17131_1 (facts : Redress.Compensation)
  | sec17131_2 (facts : Redress.Compensation)
  | sec17155 (facts : Redress.Compensation)
  | sec17147_7 (facts : Redress.Hotline)
  | secUS_139F (facts : Redress.Confinement)
  | secUS_107 (facts : Fringe.Minister)
  | secUS_122 (facts : Uniform.Retainer)
  | secUS_139B (facts : Uniform.Volunteer)
  | secUS_139C (facts : ProtectedLaw.AidPay)
  | sec17156_2 (facts : ProtectedLaw.AidPay)
  | sec17156 (facts : Aid.Grant)
  | sec17131_4 (facts : Nat × Nat)
  | sec17131_7 (facts : Fringe.IndianCountry)
  | sec17131_12 (facts : Aid.Grant)
  | sec17131_15 (facts : Aid.Grant)
  | sec17131_21 (facts : AidedPayment)
  | sec17131_22 (facts : AidedPayment)
  | sec17132_3 (facts : AidedPayment)
  | sec17132_4 (facts : Uniform.Guard)
  | sec17132_5 (facts : DeathPayment)
  | sec17132_8 (facts : Aid.Grant)
  | sec17132_9 (facts : Uniform.Claimed)
  | sec17132_10 (facts : Uniform.Claimed)
  | sec17132_11 (facts : Nat × RepaymentPlan × Nat)
  | sec17138 (facts : ExclusionLaw.Effort)
  | sec17141_5 (facts : Aid.Grant)
  deriving Repr, ToJson, FromJson

def publicExclusions : CompensationFacts → Plan Effect
  | .sec17131_1 x => ⟨"17131.1",pastAwards .restitution x⟩
  | .sec17131_2 x => ⟨"17131.2",pastAwards .settlement x⟩
  | .sec17155 x => ⟨"17155",pastAwards .claims x⟩
  | .sec17147_7 x => ⟨"17147.7",tipRows x⟩
  | .secUS_139F x => ⟨"US:139F",verdictRows x⟩
  | .secUS_107 x => ⟨"US:107",parsonageRows x⟩
  | .secUS_122 x => ⟨"US:122",retainerRows x⟩
  | .secUS_139B x => ⟨"US:139B",volunteerRows x⟩
  | .secUS_139C x => ⟨"US:139C",disabledServiceRows false x⟩
  | .sec17156_2 x => ⟨"17156.2",disabledServiceRows true x⟩
  | .sec17156 x => ⟨"17156",compensation1999 x⟩
  | .sec17131_4 x => ⟨"17131.4",healthConformity x⟩
  | .sec17131_7 x => ⟨"17131.7",countryRows x⟩
  | .sec17131_12 x => ⟨"17131.12",guaranteedRows true x⟩
  | .sec17131_15 x => ⟨"17131.15",guaranteedRows false x⟩
  | .sec17131_21 x => ⟨"17131.21",aidToStudent true x⟩
  | .sec17131_22 x => ⟨"17131.22",aidToStudent false x⟩
  | .sec17132_3 x => ⟨"17132.3",energyTransfers x⟩
  | .sec17132_4 x => ⟨"17132.4",guardCase x⟩
  | .sec17132_5 x => ⟨"17132.5",officerCase x⟩
  | .sec17132_8 x => ⟨"17132.8",privateMemorial x⟩
  | .sec17132_9 x => ⟨"17132.9",uniformRows false x⟩
  | .sec17132_10 x => ⟨"17132.10",uniformRows true x⟩
  | .sec17132_11 x => ⟨"17132.11",canceledLoans x⟩
  | .sec17138 x => ⟨"17138",utilityRows x⟩
  | .sec17141_5 x => ⟨"17141.5",trustAccountRows x⟩

def compensatedRule := readPlan publicExclusions
theorem compensated_cases (k : String) (x : CompensationFacts) (v : Judgments Effect) :
    resolve (compensatedRule k) x = some v ↔ permits (compensatedRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
