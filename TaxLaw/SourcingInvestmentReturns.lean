import TaxLaw.CompanyBusinessTests
import TaxLaw.OwnAccountInCalifornia

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (Invested AlienTrades results excludeGain screened)
open Situs (Instrument eligibleCost consistent investmentEntity)

inductive SourceOfInvestment where
  | invested (partnership : Invested)
  | ownAccount (activity : AlienTrades)
  deriving Repr, ToJson, FromJson

def corporateSitusRows (x : SourceOfInvestment) : List Finding :=
  let i : Option Invested := match x with | .invested q => some q | _ => none
  let a : Option AlienTrades := match x with | .ownAccount q => some q | _ => none
  let share := i.bind excludeGain
  let r := a.bind results
  let active := i.any (·.yearBegins ≥ 1999) || a.any (·.taxableYear ≥ 1999)
  let p := (i.map (·.distributing)).getD ⟨0,0,0,0,0,0⟩
  let valid := i.isSome && active && consistent p
  let asset := i.map (·.security)
  let named (k : Instrument) := instructionIf (valid && asset == some (.listed k))
    "Listed qualifying investment security."
  let opt := match asset with | some (.optionOn _) => true | _ => false
  let lower := match asset with | some (.partnershipInterest q) => some q | _ => none
  let tax := r.bind (·.sourcedHere)
  [optionalAmount (share.map Prod.snd) ++ balanceIf tax.isSome (tax.getD 0) ++
    reviewIf (active && share.isNone && tax.isNone)
       "Determine underlying ratios and general sourcing if the exception fails.",
   amountIf (share.any Prod.fst) 0 ++ instructionIf (share.any Prod.fst)
     "Exclude the distributive share irrespective of the ordinary state office.",
   amountIf (r.any (·.excludedSource)) 0,
   instructionIf (active && i.any (fun q => q.thisCompanyManagesOrHasOtherIncomeHere ||
      q.unitaryCompanyOrPartnershipManagesOrHasOtherIncomeHere)) "Management or other local income defeats the exception.",
   instructionIf (active && a.any (·.otherIncomeHereSelfOrUnitaryCorporation)) "Other local income defeats source exclusion.",
   instructionIf (r.any (·.notDoingBusinessUnderChapter2))
      "Trading for own account does not create Chapter 2 business nexus.",
   instructionIf active "Apply the defined investor, dealer, income and security tests.",
   instructionIf (active && a.any (·.organizedCountryOrSubdivisionOutsideUS)) "Alien corporation.",
   instructionIf (active && a.any (·.dealer864)) "IRC §864 dealer.",
   instructionIf (valid && investmentEntity p) "Investment partnership satisfies both tests.",
   ratioIf valid (eligibleCost p) p.allAssetCost,
   ratioIf valid p.interestDividendsAndQualifyingGains p.grossIncome,
   instructionIf (valid && asset.bind screened == some true) "Security qualifies.",
   named .stockOrConvertible, named .bondOrDebt, named .currencyOrConvertibleForeign,
   named .agencySecuredMortgageOrAssetBacked, named .repoOrLoanParticipation,
   named .currencyContract, named .indexOrSimilarSecurityOrFuture,
   instructionIf (valid && opt) "Option on an enumerated security qualifies.",
   instructionIf (valid && asset == some .regulatedFuture) "Regulated futures contract qualifies.",
   instructionIf (valid && lower.any investmentEntity)
       "Interest in another qualifying investment partnership." ++
     instructionIf (valid && lower.any (fun q => consistent q && !investmentEntity q))
       "Exclude the lower-tier interest from qualifying investment securities.",
   instructionIf (active && a.any (·.stocksOrSecurities864)) "Stocks or securities within IRC §864.",
   countIf active 1999]

def foreignOwnAccount (otherIncome : Bool) : AlienTrades :=
  ⟨2025,true,true,true,false,otherIncome,.residentBroker,true,120000,true⟩

theorem stock_source_separate_from_nexus :
    results (foreignOwnAccount true) = some ⟨false,true,some 120000⟩ ∧
    results (foreignOwnAccount false) = some ⟨true,true,some 0⟩ ∧
    excludeGain (ConstructionLaw.ninOne 90000) = some (true,0) ∧
    excludeGain (ConstructionLaw.ninOne 89999) = some (false,65000) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
