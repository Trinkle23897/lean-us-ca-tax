import TaxLaw.CompanyCreditAssignmentTerms
import TaxLaw.CapacityOnMainStreet
import TaxLaw.OriginallyCertifiedHires
import TaxLaw.FoodBankCertificatesAndGrants

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EmploymentCreditEvent where
  | tax17053z88z5 (x : TaxLaw.StateCreditLaw.FoodMonth)
  | tax23688z5 (x : TaxLaw.StateCreditLaw.FoodMonth)
  | tax17053z7 (x : TargetYearFacts)
  | tax23621 (x : TargetYearFacts)
  | tax17053z80 (x : TaxLaw.StateCreditLaw.HiringYear)
  | tax23629 (x : TaxLaw.StateCreditLaw.HiringYear)
  | tax17053z71 (x : AfterMainStreet)
  | tax23628 (x : AfterMainStreet)
  | tax23636 (x : AnnualLaborAllocation)
  | tax23663 (x : AppliedAssignment)
  deriving Repr, FromJson, ToJson

def stateEmploymentAndTransferPlan : EmploymentCreditEvent → Plan Effect
  | .tax17053z88z5 x => ⟨"17053.88.5",foodReceiptRows false x⟩
  | .tax23688z5 x => ⟨"23688.5",foodReceiptRows true x⟩
  | .tax17053z7 x => ⟨"17053.7",historicalHiringRows false x⟩
  | .tax23621 x => ⟨"23621",historicalHiringRows true x⟩
  | .tax17053z80 x => ⟨"17053.80",homelessHiringRows false x⟩
  | .tax23629 x => ⟨"23629",homelessHiringRows true x⟩
  | .tax17053z71 x => ⟨"17053.71",benefitFromHeadcount false x⟩
  | .tax23628 x => ⟨"23628",benefitFromHeadcount true x⟩
  | .tax23636 x => ⟨"23636",allocatedLaborRows x⟩
  | .tax23663 x => ⟨"23663",affiliateCreditRows x⟩

abbrev stateEmploymentAndTransferRule := readPlan stateEmploymentAndTransferPlan
theorem stateEmploymentAndTransfer_cases (k : String) (q : EmploymentCreditEvent) (v : Judgments Effect) :
    resolve (stateEmploymentAndTransferRule k) q = some v ↔ permits (stateEmploymentAndTransferRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
