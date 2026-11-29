import TaxLaw.ExporterIncome
namespace TaxLaw.OverseasCases
open Lean

inductive Task where
  | proRataStock (facts : Overseas.ShareCase)
  | personalCFC (facts : Overseas.SoleOwner)
  | individual962 (facts : Overseas.IndividualElection)
  | transitionBill (facts : Overseas.TransitionCase)
  | fxMoney (facts : Overseas.CurrencyCase)
  | domesticExporter (facts : Overseas.IC)
  | exportHolder (facts : Overseas.ExportInterest)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | proRataStock (r : Overseas.ShareReport)
  | personalCFC (r : Overseas.ForeignReturn)
  | individual962 (r : Overseas.ElectedTax)
  | transitionBill (r : Overseas.Installments)
  | fxMoney (r : Overseas.FX)
  | domesticExporter (r : Overseas.Findings)
  | exportHolder (r : Overseas.OwnerDISC)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .proRataStock q => toJson q
    | .personalCFC q => toJson q
    | .individual962 q => toJson q
    | .transitionBill q => toJson q
    | .fxMoney q => toJson q
    | .domesticExporter q => toJson q
    | .exportHolder q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .proRataStock x => return .proRataStock (← Overseas.allocate2025 x)
  | .personalCFC x => return .personalCFC (← Overseas.controlledTax x)
  | .individual962 x => return .individual962 (← Overseas.electedBlock x)
  | .transitionBill x => return .transitionBill (← Overseas.windingDown x)
  | .fxMoney x => return .fxMoney (← Overseas.priceFX x)
  | .domesticExporter x => return .domesticExporter (← Overseas.exportClass x)
  | .exportHolder x => return .exportHolder (← Overseas.shareholderDISC x)
end TaxLaw.OverseasCases
