import TaxLaw.FranchiseConfidentialAdvice
import TaxLaw.FranchiseLienRelease
import TaxLaw.FranchiseOpinionRights
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FranchiseAdviceAndCostsQuestion where
  | ca21012 (facts : AdviceRecord)
  | ca21013 (facts : BoardFees)
  deriving Repr, ToJson, FromJson

def franchiseAdviceAndCostsPlan : FranchiseAdviceAndCostsQuestion → Plan Effect
  | .ca21012 x => stateAdviceRows "21012" x
  | .ca21013 x => boardExpenseRows "21013" x

abbrev franchiseAdviceAndCostsRule := readPlan franchiseAdviceAndCostsPlan
theorem franchiseAdviceAndCosts_cases (key : String) (x : FranchiseAdviceAndCostsQuestion) (v : Judgments Effect) :
    resolve (franchiseAdviceAndCostsRule key) x = some v ↔ permits (franchiseAdviceAndCostsRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseLevyRemediesQuestion where
  | ca21016 (facts : FTBEnforcement)
  | ca21017 (facts : Nat × IndexAdjustment)
  | ca21018 (facts : BusinessLoss)
  | ca21019 (facts : RecordedLien)
  | ca21020 (facts : Nat × LicenseWarning)
  deriving Repr, ToJson, FromJson

def franchiseLevyRemediesPlan : FranchiseLevyRemediesQuestion → Plan Effect
  | .ca21016 x => enforcementRows "21016" x
  | .ca21017 x => wageExemption "21017" x
  | .ca21018 x => franchiseLossRows "21018" x
  | .ca21019 x => correctedLienRows "21019" x
  | .ca21020 x => franchiseSuspension "21020" x

abbrev franchiseLevyRemediesRule := readPlan franchiseLevyRemediesPlan
theorem franchiseLevyRemedies_cases (key : String) (x : FranchiseLevyRemediesQuestion) (v : Judgments Effect) :
    resolve (franchiseLevyRemediesRule key) x = some v ↔ permits (franchiseLevyRemediesRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseJudicialClaimsQuestion where
  | ca21021 (facts : FtbInjury)
  | ca21022 (facts : ProfessionalTrade)
  | ca21028 (facts : PrivilegeClaim)
  deriving Repr, ToJson, FromJson

def franchiseJudicialClaimsPlan : FranchiseJudicialClaimsQuestion → Plan Effect
  | .ca21021 x => ftbInjuryRows "21021" x
  | .ca21022 x => tradedInformationRows "21022" x
  | .ca21028 x => privilegeRows "21028" x

abbrev franchiseJudicialClaimsRule := readPlan franchiseJudicialClaimsPlan
theorem franchiseJudicialClaims_cases (key : String) (x : FranchiseJudicialClaimsQuestion) (v : Judgments Effect) :
    resolve (franchiseJudicialClaimsRule key) x = some v ↔ permits (franchiseJudicialClaimsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
