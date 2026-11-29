import TaxLaw.DistrictPortions
namespace TaxLaw.CountyEqualizationCases
open Lean

inductive Task where
  | countyClock (facts : CountyEqualization.Application)
  | twoClocks (facts : CountyEqualization.OpenCase)
  | exchangeRight (facts : CountyEqualization.Exchange)
  | boardMember (facts : CountyEqualization.Candidate)
  | hearingTrack (facts : CountyEqualization.Referral)
  | countyGroup (facts : CountyEqualization.Multicounty)
  | currentRoll (facts : CountyEqualization.RollHistory)
  | districtTax (facts : CountyEqualization.District)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | countyClock (r : CountyEqualization.Timeliness)
  | twoClocks (r : CountyEqualization.DefaultOutcome)
  | exchangeRight (r : CountyEqualization.Rights)
  | boardMember (r : CountyEqualization.Eligible)
  | hearingTrack (r : CountyEqualization.PanelAction)
  | countyGroup (r : CountyEqualization.Geography)
  | currentRoll (r : CountyEqualization.Current)
  | districtTax (r : CountyEqualization.Split)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .countyClock q => toJson q
    | .twoClocks q => toJson q
    | .exchangeRight q => toJson q
    | .boardMember q => toJson q
    | .hearingTrack q => toJson q
    | .countyGroup q => toJson q
    | .currentRoll q => toJson q
    | .districtTax q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .countyClock x => return .countyClock (← CountyEqualization.filing x)
  | .twoClocks x => return .twoClocks (← CountyEqualization.delayed x)
  | .exchangeRight x => return .exchangeRight (CountyEqualization.exchange x)
  | .boardMember x => return .boardMember (← CountyEqualization.checkNomination x)
  | .hearingTrack x => return .hearingTrack (← CountyEqualization.panel x)
  | .countyGroup x => return .countyGroup (CountyEqualization.multiResult x)
  | .currentRoll x => return .currentRoll (← CountyEqualization.current x)
  | .districtTax x => return .districtTax (← CountyEqualization.district x)
end TaxLaw.CountyEqualizationCases
