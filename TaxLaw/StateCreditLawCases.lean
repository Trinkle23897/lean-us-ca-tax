import TaxLaw.ScopedCreditCertificates
namespace TaxLaw.StateCreditLawCases
open Lean

inductive Task where
  | separateRent (facts : StateCreditLaw.RentingPair)
  | supportedHire (facts : StateCreditLaw.CertifiedHire)
  | hiredCorporation (facts : StateCreditLaw.CertifiedHire)
  | historicHome (facts : StateCreditLaw.HistoricOwner)
  | productionOwner (facts : StateCreditLaw.ScreenOwner)
  | textStateCredit (facts : StateCreditLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | separateRent (r : StateCreditLaw.RentedReturns)
  | supportedHire (r : ExpenseLaw.BusinessReport)
  | hiredCorporation (r : Incentives.Applied)
  | historicHome (r : StateCreditLaw.RestoredForms)
  | productionOwner (r : StateCreditLaw.ProductionForms)
  | textStateCredit (r : StateCreditLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .separateRent q => toJson q
    | .supportedHire q => toJson q
    | .hiredCorporation q => toJson q
    | .historicHome q => toJson q
    | .productionOwner q => toJson q
    | .textStateCredit q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .separateRent x => return .separateRent (← StateCreditLaw.rentalPair x)
  | .supportedHire x => return .supportedHire (← StateCreditLaw.hiringTrade x)
  | .hiredCorporation x => return .hiredCorporation (← StateCreditLaw.hiredCompany x)
  | .historicHome x => return .historicHome (← StateCreditLaw.homeTax x)
  | .productionOwner x => return .productionOwner (← StateCreditLaw.filmOwner x)
  | .textStateCredit x => return .textStateCredit (StateCreditLaw.consequence x)
end TaxLaw.StateCreditLawCases
