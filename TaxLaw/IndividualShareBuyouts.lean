import TaxLaw.MarketEntries
import TaxLaw.ShareholderPremium

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

abbrev BuyoutHolder := SpecialTransfers.RepurchaseReturn
abbrev BuyoutTaxes := SpecialTransfers.PremiumTax
def buyoutFiled (x : BuyoutHolder) := (SpecialTransfers.repurchased x).toOption

def unequalAcquisitionRows (x : SpecialTransfers.Repurchase) : TradeRows :=
  let covered := SpecialTransfers.reaches x && !x.sameTermsOfferedToAllHolders
  let qualifying (b : Bool) := traceIf b "Relevant to greenmail determination"
  let tax := ratioIf covered (SpecialTransfers.surcharge x) 100

  [[tax],
   [qualifying x.considerationFromIssuerOrConcertedToAcquireOwnShares],
   [qualifying x.lessThanTwoYearsAtAgreementUnder1223],
   [qualifying x.withinTwoYearPeriodEndingOnAcquisition],
   [qualifying (x.madeBy == .holder)],
   [qualifying (x.madeBy == .concerted)],
   [qualifying (x.madeBy == .related267or707bToHolderOrConcerted)],
   [qualifying x.madeOrThreatenedOfferRequiredOrWouldRequireRegulatoryFiling],
   [valueIf x.sameTermsOfferedToAllHolders 0],
   [valueIf covered x.gainOrOtherIncomeIncludingRelatedPayments],
   [qualifying covered],
   [qualifying x.madeOrThreatenedOfferRequiredOrWouldRequireRegulatoryFiling],
   [qualifying (x.madeBy == .related267or707bToHolderOrConcerted)],
   [tax],
   [traceIf covered "Deficiency procedures as for subtitle A"]]

theorem tax_independent_of_recognition (x : SpecialTransfers.Repurchase) (amount : Nat) :
    SpecialTransfers.surcharge {x with recognizedDollars := amount} =
      SpecialTransfers.surcharge x := by rfl

def sharePremiumCalcRule (k : String) (x : BuyoutHolder) : Option (Resolution BuyoutTaxes) := do
  guard (["US:5881"].contains k)
  let r ← buyoutFiled x
  return .onlyWhen true r r

theorem sharePremiumCalc_exact (k : String) (x : BuyoutHolder) (r : BuyoutTaxes) :
    resolve (sharePremiumCalcRule k) x = some r ↔ permits (sharePremiumCalcRule k) x r :=
  prescribed_effect _ _ _

inductive GreenmailQuestion where
  | unequalAcquisition (facts : SpecialTransfers.Repurchase)
  deriving Repr, ToJson, FromJson

def sharePremiumPlan : GreenmailQuestion → Plan TradeEffect
  | .unequalAcquisition x => ⟨"US:5881",unequalAcquisitionRows x⟩

abbrev sharePremiumRule := readPlan sharePremiumPlan
theorem sharePremium_cases (k : String) (x : GreenmailQuestion) (v : Judgments TradeEffect) :
    resolve (sharePremiumRule k) x = some v ↔ permits (sharePremiumRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
