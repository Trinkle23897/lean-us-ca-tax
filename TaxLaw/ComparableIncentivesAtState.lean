import TaxLaw.InStateEmployeeAndUtilityPrograms

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ClaimOnStateTax where
  | tax17053z12 (x : TaxLaw.StateCreditLaw.Shipment)
  | tax23608 (x : TaxLaw.StateCreditLaw.Shipment)
  | tax17053z6 (x : TaxLaw.StateCreditLaw.Corrections)
  | tax23624 (x : TaxLaw.StateCreditLaw.Corrections)
  | tax17053z30 (x : TaxLaw.ConstructionLaw.Habitat × Nat)
  | tax23630 (x : TaxLaw.ConstructionLaw.Habitat × Nat)
  | tax17053z42 (x : TaxLaw.ExpenseLaw.AccessYear × Nat)
  | tax23642 (x : TaxLaw.ExpenseLaw.AccessYear × Nat)
  | tax17053z40 (x : TaxLaw.StateCreditLaw.Lines)
  | tax23640 (x : TaxLaw.StateCreditLaw.Lines)
  | tax17053z64 (x : LicensedWorkforce)
  | tax23664 (x : LicensedWorkforce)
  | tax17053z82 (x : TaxLaw.StateCreditLaw.LicenseYear)
  | tax23682 (x : TaxLaw.StateCreditLaw.LicenseYear)
  | tax17053z87 (x : TaxLaw.StateCreditLaw.Admission × TaxLaw.StateCreditLaw.SpecialFund)
  | tax23687 (x : TaxLaw.StateCreditLaw.Admission × TaxLaw.StateCreditLaw.SpecialFund)
  deriving Repr, FromJson, ToJson

def localCreditCertificatesPlan : ClaimOnStateTax → Plan Effect
  | .tax17053z12 x => ⟨"17053.12",sharedFreight false x⟩
  | .tax23608 x => ⟨"23608",sharedFreight true x⟩
  | .tax17053z6 x => ⟨"17053.6",jointCorrectionsPay false x⟩
  | .tax23624 x => ⟨"23624",jointCorrectionsPay true x⟩
  | .tax17053z30 x => ⟨"17053.30",habitatCreditRows false x⟩
  | .tax23630 x => ⟨"23630",habitatCreditRows true x⟩
  | .tax17053z42 x => ⟨"17053.42",accessBandRows false x⟩
  | .tax23642 x => ⟨"23642",accessBandRows true x⟩
  | .tax17053z40 x => ⟨"17053.40",transmissionCostRows false x⟩
  | .tax23640 x => ⟨"23640",transmissionCostRows true x⟩
  | .tax17053z64 x => ⟨"17053.64",qualifiedPayRows false x⟩
  | .tax23664 x => ⟨"23664",qualifiedPayRows true x⟩
  | .tax17053z82 x => ⟨"17053.82",approvedEquityLicense false x⟩
  | .tax23682 x => ⟨"23682",approvedEquityLicense true x⟩
  | .tax17053z87 x => ⟨"17053.87",campusFundRows false x⟩
  | .tax23687 x => ⟨"23687",campusFundRows true x⟩

abbrev localCreditCertificatesRule := readPlan localCreditCertificatesPlan
theorem localCreditCertificates_cases (k : String) (q : ClaimOnStateTax) (v : Judgments Effect) :
    resolve (localCreditCertificatesRule k) q = some v ↔ permits (localCreditCertificatesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
