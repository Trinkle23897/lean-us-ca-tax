import TaxLaw.CompanyBusinessTests
import TaxLaw.ExitReturn
import TaxLaw.SpinPurchaseHistory

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open International (ExitTest expatriation)
inductive LegacyProperty where
  | usLocatedNonsecurity | domesticIssuerOrDebtor | foreignCompanyShares | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive CountryOfBirth where
  | own | spouse | parent | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure FormerCitizenGain where
  test : ExitTest
  singleGainOrExchangeDate : Date
  property : LegacyProperty
  lot : International.GainLot
  diminishedRisk : List SuspendedPeriod := []
  -- option = put, specialStock = another holder's call.
  maxForeignOwnershipInEarlierTwoYears : JointPower := ⟨0,0⟩
  correspondingEarningsBeforeLoss : Nat := 0
  bornDualStillCitizen : Bool := false
  neverResident : Bool := false
  neverHeldUSPassport : Bool := false
  bornUSCitizen : Bool := false
  neitherParentUSCitizen : Bool := false
  eachPriorTenCalendarYearsAtMost30Days : Bool := false
  atMost30InEachOfTenYearsEndingAtLoss : Bool := false
  regulatedResidentClassException : Bool := false
  inUS : Nat := 0
  employmentDays : Nat := 0
  employerRelated : Bool := false
  employerNotPermitted : Bool := false
  timelyNewHomeBirthCountry : CountryOfBirth := .none
  fullyTaxableThere : Bool := false
  wouldDeferGain : Bool := false
  fromUSToForeignSource : Bool := false
  validContinuingSourceAgreement : Bool := false
  removalOrOtherRegulatedExchange : Bool := false
  domesticTangibleRemoval : Bool := false
  basisTraceContributionBeforeOriginalExpiry : Bool := false
  wouldControlAsUSShareholder : Bool := false
  propertyDeemedSoldFraction : Markets.Fraction := ⟨0,1⟩
  baseline871 : Nat
  computed877BeforeForeignReduction : Nat
  taxOnAdditionalForeignIncome : Nat
  regulatoryScopeDatesAssetAndComparativeTaxesEstablished : Bool
  deriving Repr, ToJson, FromJson

def formerThreshold (year : Nat) : Nat :=
  if year == 2004 then 124000 else if year == 2005 then 127000 else
  if year == 2006 then 131000 else if year == 2007 then 136000 else if year == 2008 then 139000 else 206000
def expiredNationality (x : FormerCitizenGain) := x.test.how matches .citizen ..
def historicalCutoff (d : Date) := decide (20040603 < d.stamp ∧ d.stamp < 20080617)
def oldLossException (x : FormerCitizenGain) :=
  expiredNationality x && x.eachPriorTenCalendarYearsAtMost30Days &&
    ((x.bornDualStillCitizen && x.neverResident && x.neverHeldUSPassport) ||
     (x.bornUSCitizen && x.neitherParentUSCitizen && x.test.before18Years6Months))
def employmentRelief (x : FormerCitizenGain) :=
  !x.employerRelated && !x.employerNotPermitted &&
    ((x.timelyNewHomeBirthCountry != .none && x.fullyTaxableThere) || x.atMost30InEachOfTenYearsEndingAtLoss)
def remainingDays877 (x : FormerCitizenGain) :=
  x.inUS - (if employmentRelief x then min 30 x.employmentDays else 0)
def reachedByLegacy (x : FormerCitizenGain) (loss : Date) :=
  let certificate := x.test.certifiedComplianceAndEvidence
  let money := x.test.netTaxPrecedingFive.sum > 5*formerThreshold loss.year || x.test.netWorth ≥ 2000000
  historicalCutoff loss && (expiredNationality x || !x.regulatedResidentClassException) &&
    (!certificate || (money && !oldLossException x))
def historicalSourceGain (x : FormerCitizenGain) :=
  let profit := International.appreciated x.lot
  match x.property with
  | .usLocatedNonsecurity | .domesticIssuerOrDebtor => profit
  | .foreignCompanyShares =>
    if powerSize x.maxForeignOwnershipInEarlierTwoYears > 5000 then min profit x.correspondingEarningsBeforeLoss else 0
  | .other => 0
structure LegacyAssessment where
  suspendedDays : Nat
  withinExtendedYear : Bool
  treatAsResident : Bool
  supplementalUSGain : Nat
  alternativeTax : Option Nat
  deriving Repr, DecidableEq, ToJson
def alternativeOnFormerGain (x : FormerCitizenGain) : Option LegacyAssessment := do
  let d ← expatriation x.test.how
  let sale := x.singleGainOrExchangeDate
  let anniv := ISO.afterMonths d 120
  guard (x.regulatoryScopeDatesAssetAndComparativeTaxesEstablished && International.validExit x.test &&
    (historicalCutoff d || d.valid2025) && anniv.valid && sale.valid2025 && sale.stamp ≥ d.stamp &&
    (!expiredNationality x || x.lot.residentFloorAdjustment == 0) &&
    x.employmentDays ≤ x.inUS && x.inUS ≤ 365 && x.propertyDeemedSoldFraction.valid &&
    powerSize x.maxForeignOwnershipInEarlierTwoYears ≤ 10000 &&
    x.diminishedRisk.all (fun v => v.first.valid && v.last.valid && v.first.stamp ≤ v.last.stamp))
  let blocked := elapsedBlocked d sale x.diminishedRisk
  let own := reachedByLegacy x d && civilDay (Date.mk 2025 12 31) < civilDay anniv+blocked
  let resident := own && remainingDays877 x > 30
  let saleGain := International.appreciated x.lot
  let report := if x.wouldDeferGain then
      if x.fromUSToForeignSource && !x.validContinuingSourceAgreement then saleGain else 0
    else if x.basisTraceContributionBeforeOriginalExpiry && x.wouldControlAsUSShareholder then
      International.weight saleGain x.propertyDeemedSoldFraction
    else historicalSourceGain x
  let additional := if own && !resident then report else 0
  let greater := max x.baseline871 (x.computed877BeforeForeignReduction-x.taxOnAdditionalForeignIncome)
  return ⟨blocked,own,resident,additional,if !own || resident then none else some greater⟩

def formerEquityGain (elapsed : Bool) : FormerCitizenGain :=
  let q := International.citizenLoss false true
  let status : International.LossOfStatus := .citizen (some ⟨2008,1,2⟩) none (some ⟨2008,1,4⟩) none
  {test := {q with how := status}, singleGainOrExchangeDate := ⟨2025,10,1⟩,
   property := .domesticIssuerOrDebtor,lot := ⟨30000,0,false,110000,true⟩,
   diminishedRisk := if elapsed then [] else [⟨.option,⟨2009,1,1⟩,⟨2018,1,1⟩⟩],
   baseline871 := 3000,computed877BeforeForeignReduction := 7000,taxOnAdditionalForeignIncome := 2200,
   regulatoryScopeDatesAssetAndComparativeTaxesEstablished := true}
theorem historic_clock_can_remain_open :
    (alternativeOnFormerGain (formerEquityGain false)).bind (·.alternativeTax) = some 4800 ∧
    (alternativeOnFormerGain (formerEquityGain true)).map (·.withinExtendedYear) = some false ∧
    historicalCutoff ⟨2008,6,16⟩ = true ∧ historicalCutoff ⟨2008,6,17⟩ = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
