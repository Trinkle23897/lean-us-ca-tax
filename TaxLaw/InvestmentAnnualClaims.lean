import TaxLaw.RehabilitationReading
import TaxLaw.InvestmentRestrictions
import TaxLaw.EarnedBusinessCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def investmentAssets (lots : List CreditLot) : Incentives.Assets :=
  let atSection := fun (c : CreditSection) => lotTotal (lots.filter
    (fun z => z.component == c && z.origin == 2025))
  ⟨atSection .c47,atSection .c48,atSection .c48A,atSection .c48B,
    atSection .c48C,atSection .c48D,atSection .c48E⟩

def investmentRows (x : Incentives.Assets) : CreditRows :=
  [Incentives.investmentTotal x,x.rehabilitation,x.energy,x.coal,x.gasification,
    x.advancedEnergy,x.advancedManufacture,x.cleanElectric].map (fun n => [money true n])

structure RestorationFile where
  claim : RestorationClaim
  progress : Option RestorationProgress
  deriving Repr, ToJson, FromJson

inductive PropertyCreditIssue where
  | originalInvestment (a : Incentives.Assets)
  | qualifiedRestoration (x : RestorationFile)
  | leveragedProperty (q : RiskReview)
  | lossOfPropertyUse (x : InvestmentReview)
  deriving Repr, ToJson, FromJson

def propertyPlan : PropertyCreditIssue → Plan CreditEffect
  | .originalInvestment a => ⟨"US:46",investmentRows a⟩
  | .qualifiedRestoration p => ⟨"US:47",valueRehabilitation p.claim ++ progressRows p.progress⟩
  | .leveragedProperty q => ⟨"US:49",atRiskRows q⟩
  | .lossOfPropertyUse x => ⟨"US:50",recaptureInstructions x.property ++ investmentUseRules x⟩

abbrev propertyClaimsRule := readPlan propertyPlan
theorem propertyClaims_cases (k : String) (x : PropertyCreditIssue) (v : Judgments CreditEffect) :
    resolve (propertyClaimsRule k) x = some v ↔ permits (propertyClaimsRule k) x v :=
  prescribed_effect _ _ _

def mixedInvestment : Incentives.Assets :=
  investmentAssets [currentLot .c47 8000,currentLot .c48C 7000,currentLot .c48E 3000,
    {currentLot .c48E 6000 with origin := 2026},currentLot .c45 500]

theorem current_investment_excludes_carries_and_production :
    Incentives.investmentTotal mixedInvestment = 18000 := by decide +kernel

def dispositionBundle : InvestmentReview := ⟨earlyDisposition 2,ordinaryAssetUse,20000,none⟩
def protectedBuilding : RestorationFile := ⟨borrowingForLandmark 80000,none⟩

end TaxLaw.BusinessCreditsLaw
