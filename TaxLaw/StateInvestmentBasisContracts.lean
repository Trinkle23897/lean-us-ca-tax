import TaxLaw.CharacterAtStateDisposition
import TaxLaw.CaliforniaFundBase

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateInvestmentEvent where
  | tax24871 (x : RegulatedCompanyBase)
  | tax24872 (x : TaxLaw.Funds.LeaseReturn)
  | tax24872z4 (x : TaxLaw.EntityIncomeLaw.TenantService × TaxLaw.Funds.Foreclosed)
  | tax24872z6 (x : TaxLaw.EntityIncomeLaw.TrustElection)
  | tax24872z7 (x : FederalReitPenalties)
  | tax24875 (x : Bool)
  | tax24876 (x : TaxLaw.Funds.Amendment)
  | tax17088z1 (x : TaxLaw.Funds.Amendment)
  | tax24901 (x : StateAssetSale)
  | tax24905 (x : TaxLaw.Overseas.CurrencyCase)
  | tax17078 (x : TaxLaw.Overseas.CurrencyCase)
  | tax24911 (x : AdjustmentsForStateAsset)
  | tax24914 (x : California.Date × TaxLaw.ReplacementLaw.Origin)
  | tax24915 (x : TaxLaw.ReplacementLaw.GiftAdjustment)
  | tax24916 (x : StateCapitalEntry)
  | tax24918 (x : CombinedDebtBasis)
  | tax24962 (x : TaxLaw.Disposition.CompanyOrigin)
  | tax24966 (x : TaxLaw.Disposition.DividendFacts)
  | tax24990z4 (x : LandDevelopmentHere)
  | tax24990z5 (x : TaxLaw.Periods.CompanyLoss)
  | tax24990z6 (x : String × TaxLaw.AssetCharacterLaw.Collation)
  | tax18165 (x : String × TaxLaw.AssetCharacterLaw.Collation)
  | tax24993 (x : ContinuingCareLoan)
  | tax18180 (x : ContinuingCareLoan)
  deriving Repr, FromJson, ToJson

def taxableCaliforniaAssetsPlan : StateInvestmentEvent → Plan Effect
  | .tax24871 x => ⟨"24871",stateFundIncome x⟩
  | .tax24872 x => ⟨"24872",reitIncomeHere x⟩
  | .tax24872z4 x => ⟨"24872.4",localForeclosure x⟩
  | .tax24872z6 x => ⟨"24872.6",bindingTrustEvent x⟩
  | .tax24872z7 x => ⟨"24872.7",reitPenaltyRows x⟩
  | .tax24875 x => ⟨"24875",stateSpecialSecuritization x⟩
  | .tax24876 x => ⟨"24876",mortgageAmendmentRows x⟩
  | .tax17088z1 x => ⟨"17088.1",mortgageAmendmentRows x⟩
  | .tax24901 x => ⟨"24901",stateTermRows x⟩
  | .tax24905 x => ⟨"24905",fxHere x⟩
  | .tax17078 x => ⟨"17078",fxHere x⟩
  | .tax24911 x => ⟨"24911",adjustedLotRows x⟩
  | .tax24914 x => ⟨"24914",stateGiftOrigin x⟩
  | .tax24915 x => ⟨"24915",increasedForGift x⟩
  | .tax24916 x => ⟨"24916",stateCapitalRows x⟩
  | .tax24918 x => ⟨"24918",unitaryDebtRows x⟩
  | .tax24962 x => ⟨"24962",oldDispositionBasis x⟩
  | .tax24966 x => ⟨"24966",stockReductionRows x⟩
  | .tax24990z4 x => ⟨"24990.4",landHereRows x⟩
  | .tax24990z5 x => ⟨"24990.5",stateLossDestination x⟩
  | .tax24990z6 x => ⟨"24990.6",stateIntangibleRows true x⟩
  | .tax18165 x => ⟨"18165",stateIntangibleRows false x⟩
  | .tax24993 x => ⟨"24993",careLoanRows x⟩
  | .tax18180 x => ⟨"18180",careLoanRows x⟩

abbrev taxableCaliforniaAssetsRule := readPlan taxableCaliforniaAssetsPlan
theorem taxableCaliforniaAssets_cases (k : String) (q : StateInvestmentEvent) (v : Judgments Effect) :
    resolve (taxableCaliforniaAssetsRule k) q = some v ↔ permits (taxableCaliforniaAssetsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
