import TaxLaw.PartyAndTerminalDeductions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive UseAndCosts where
  | homeUse280A (facts : HomeUse)
  | subsidiary176 (facts : CitizenService)
  | leaseTerm178 (facts : AcquiredLease)
  | damage186 (facts : CivilRecovery)
  | mineClaims192 (facts : MineFunding)
  | withdraw194A (facts : WithdrawalContribution)
  | political276 (facts : PoliticalOutlay)
  | terminal281 (facts : TerminalYear)
  deriving Repr, ToJson, FromJson

def useAndCosts : UseAndCosts → Plan Effect
  | .homeUse280A x => ⟨"US:280A",homeCostRows x ++ residenceRows x⟩
  | .subsidiary176 x => ⟨"US:176",serviceRows x⟩
  | .leaseTerm178 x => ⟨"US:178",leaseRows x⟩
  | .damage186 x => ⟨"US:186",recoveryRows x⟩
  | .mineClaims192 x => ⟨"US:192",mineFundingRows x⟩
  | .withdraw194A x => ⟨"US:194A",withdrawalRows x⟩
  | .political276 x => ⟨"US:276",politicalRows x⟩
  | .terminal281 x => ⟨"US:281",terminalRows x⟩

def industryChargesRule := readPlan useAndCosts
theorem industryCharges_cases (k : String) (x : UseAndCosts) (v : Judgments Effect) :
    resolve (industryChargesRule k) x = some v ↔ permits (industryChargesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
