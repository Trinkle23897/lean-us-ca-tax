import TaxLaw.OpeningAndDrawingRothFunds
import TaxLaw.IRAPoolAndRedeposit
import TaxLaw.IRACharitableAndHsaFunding
import TaxLaw.SimpleArrangementAndTransition

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Retirement RetirementLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure AnnualIRAFacts where
  account : TermsOfIRA
  transferYear : Option IRATransferYear := none
  gift : Option FromIRA := none
  splitGift : Option SplitIRAInterest := none
  hsa : IRAToHealthAccount := {}
  simplified : Option SimplifiedEmployerPension := none
  salaryArrangement : Option SalaryReductionPlan := none
  deriving Repr, ToJson, FromJson

def iraAccountRows (x : AnnualIRAFacts) :=
  let q := x.transferYear.getD (fundingFromIRA 0)
  let present := x.transferYear.isSome
  let nonePaid := {amy with gift := {amy.gift with amount := 0, trusteeToEligibleOutrightPublicCharity := false}}
  List.flatten [
    individualAccountRows x.account,
    whenPlanApplies present (individualTransferRows q),
    whenPlanApplies (x.gift.isSome || x.hsa.elects)
      (charitableOrHealthRows (x.gift.getD nonePaid) x.splitGift x.hsa),
    lostAccountStatusRows x.account,
    whenPlanApplies x.simplified.isSome (simplifiedEmployeeRows (x.simplified.getD (ownerSalaryDeferrals 0))),
    accountInvestmentRows x.account,
    whenPlanApplies present (individualBasisRows q),
    whenPlanApplies x.salaryArrangement.isSome
      (salaryReductionRows (x.salaryArrangement.getD (expandingSalaryArrangement 2)))]

def employerContributionReturn : AnnualIRAFacts :=
  {account := {simpleLimit := some 31550}, salaryArrangement := some (expandingSalaryArrangement 2)}

def charitableAnnuityReturn : AnnualIRAFacts :=
  {account := {ageAtYearEnd := 75}, gift := some qcdAtFullLimit, splitGift := some (annualGiftToAnnuity 500)}

def ordinaryPensionTransfers : AnnualIRAFacts :=
  {account := bullionInAccount true, transferYear := some (fundingFromIRA 0)}

structure ConvertAndDraw where
  basis : Basis
  converted : Nat
  drawn : RothOwner
  conversionOn : California.Date
  onlyTraditionalDistributionWasEligibleConversion : Bool
  deriving Repr, FromJson, ToJson

structure ResultsOfConversion where
  federal : Retirement.Recovery
  state : Retirement.Recovery
  drawFromRoth : Retirement.Allocation
  deriving Repr, ToJson, DecidableEq

def taxesOnConversionAndDraw (x : ConvertAndDraw) : Option ResultsOfConversion := do
  let q := x.drawn
  let f := q.primary
  guard (x.onlyTraditionalDistributionWasEligibleConversion && x.conversionOn.valid2025 &&
    f.born.stamp ≤ x.conversionOn.stamp && x.conversionOn.stamp ≤ f.distributed.stamp &&
    datesRoth false f && !f.correctedExcess && !f.specialPurposeIRA &&
    q.eligibleLiveOrdinaryRothNoAdditionalExceptionsOrPriorRecapture &&
    sequenceOK (f.firstContributionTaxYear-1) q.conversionBalances &&
    q.conversionBalances.all (·.year < 2025))
  let us := account x.basis x.converted false
  let state := account x.basis x.converted true
  let lot : Conversion := ⟨2025,x.converted,us.taxable,state.taxable⟩
  return ⟨us,state,allocate {q with conversionBalances := q.conversionBalances ++ [lot]}⟩

def conversionYearRule (k : String) (x : ConvertAndDraw) : Option (Resolution ResultsOfConversion) := do
  guard (["US:408","US:408A","17085","17507"].contains k)
  let result ← taxesOnConversionAndDraw x
  return .onlyWhen true result result

theorem conversionYear_cases (k : String) (x : ConvertAndDraw) (y : ResultsOfConversion) :
    resolve (conversionYearRule k) x = some y ↔ permits (conversionYearRule k) x y :=
  prescribed_effect _ _ _

def distributionAfterConversion (n : Nat) : ConvertAndDraw :=
  ⟨⟨5000,5000,1500,0,[15000]⟩,10000,
     {form5329 0 with amount := n, conversionBalances := []},⟨2025,3,18⟩,true⟩

def figuresAfterConversion (n : Nat) :=
  (taxesOnConversionAndDraw (distributionAfterConversion n)).map fun r =>
    (r.federal.taxable,r.state.taxable,r.drawFromRoth.taxableEarnings,
      r.drawFromRoth.federalPenaltyBase,r.drawFromRoth.californiaPenaltyBase)

theorem converted_income_carries_into_separate_five_year_ledgers :
    figuresAfterConversion 4000 = some (8000,6500,0,0,0) ∧
    figuresAfterConversion 13000 = some (8000,6500,0,8000,6500) ∧
    figuresAfterConversion 15000 = some (8000,6500,1000,9000,7500) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
