import TaxLaw.BusinessConnection
import TaxLaw.PaymentsLedger
import TaxLaw.ForeignIndividualLandSale
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open International (AlienExclusion AlienAmount)
open Marketplace (FuelUse)
deriving instance Repr, ToJson, FromJson for AlienExclusion, AlienAmount, Marketplace.Withheld, FuelUse

-- Amounts refer to one tax year. Compute protected credits before the
-- §874 filing test. Connected deductions are net of all other limits.
structure AlienBenefits where
  fullAccurateReturnQualifies : Bool
  eciAllocatedDeduction : Nat
  unconnectedOrdinaryDeductions : Nat
  additionalAllowedUSCasualtyTheft : Nat
  additionalAllowedCharity : Nat
  withheld31 : Nat
  withheld33 : Nat
  fuel : FuelUse
  permissible906 : Nat
  disallowed901Outside906 : Nat
  otherAllowableCredits : Nat
  deriving Repr, ToJson, FromJson

def survives874 (q : AlienBenefits) :=
  q.withheld31+q.withheld33+Marketplace.counted q.fuel

def properClaim (x : FuelUse) :=
  x.timelyClaimPayable6421≤x.amount6421 && x.timelyClaimPayable6427≤x.amount6427

-- §151's exemption amount is zero for 2025.
def ordinary874 (s : AlienBenefits) :=
  if s.fullAccurateReturnQualifies then
    (s.eciAllocatedDeduction+s.additionalAllowedUSCasualtyTheft+s.additionalAllowedCharity,
     survives874 s+s.permissible906+s.otherAllowableCredits)
  else (0,survives874 s)

structure ForeignBasket where
  individualNRAOrForeignCorporationEngagedHere : Bool
  exceptForStatusForcedOnUSSource : Nat
  eligibleECITaxesIncludingThatPortion : Nat
  capUnder904OnlyECI : Nat
  beforeCreditConnectedTax : Nat
  deriving Repr, ToJson, FromJson

inductive BenefitTest where
  | items (listOfReceipts : List AlienAmount)
  | deductionsAndCredits (x : AlienBenefits)
  | foreignCredit (x : ForeignBasket)
  | agentAlreadyPaid (starts : List Date) (method : Marketplace.Withheld) (eligibleAmount : Nat)
  | fuel (x : FuelUse)
  | affiliate (nonresidentOrForeignCompany member partnershipEngaged beneficiary estateOrTrustEngaged : Bool)
  | noQualifyingReturn (q : NonresidentSale) (filed : Bool)
  deriving Repr, ToJson, FromJson

inductive BenefitResult where
  | outside
  | taxableGrossBeforeTreaty (amount : Nat)
  | available (deductionsOnlyAgainstECI credits : Nat)
  | creditOnlyAgainstECI (eligibleUnder906 thresholded : Nat)
  | periodCredit (period : Nat) (credit : Nat)
  | remainingFuelCredit (amount : Nat)
  | imputeTradeOrBusiness (imputed : Bool)
  | yearBalance (result : SettledSale)
  deriving Repr, ToJson, DecidableEq

def followingECI (q : ForeignBasket) : Nat :=
  min (q.eligibleECITaxesIncludingThatPortion-q.exceptForStatusForcedOnUSSource)
        (min q.capUnder904OnlyECI q.beforeCreditConnectedTax)

def benefitRule : String → BenefitTest → Option (Resolution BenefitResult)
  | "US:872", .items entries =>
    some (.onlyWhen true .outside (.taxableGrossBeforeTreaty (entries.map International.beforeTreaty).sum))
  | k, .deductionsAndCredits x => do
    guard (["US:873","US:874","US:33"].contains k && properClaim x.fuel)
    let (d,c) := ordinary874 x
    return .onlyWhen true .outside (.available d c)
  | k, .foreignCredit q => do
    guard (["US:27","US:906"].contains k && q.exceptForStatusForcedOnUSSource≤q.eligibleECITaxesIncludingThatPortion)
    return .onlyWhen q.individualNRAOrForeignCorporationEngagedHere .outside
      (.creditOnlyAgainstECI (q.eligibleECITaxesIncludingThatPortion-q.exceptForStatusForcedOnUSSource)
                             (followingECI q))
  | "US:31", .agentAlreadyPaid starts method n => do
    guard (starts.all Date.valid)
    let t ← Marketplace.startDate starts method
    guard (starts.any (fun day => day.stamp==t))
    return .onlyWhen true .outside (.periodCredit t n)
  | "US:34", .fuel x => do
    guard (properClaim x)
    return .onlyWhen true .outside (.remainingFuelCredit (Marketplace.counted x))
  | "US:875", .affiliate subject member here beneficiary trustee =>
    some (.onlyWhen subject .outside (.imputeTradeOrBusiness (member && here || beneficiary && trustee)))
  | k,.noQualifyingReturn s filed => do
    guard (["US:873","US:874"].contains k)
    let input := if filed then s else {s with currentStatePaymentItemizableDollars := 0}
    let ans ← resolve (foreignGainRule "US:897") input
    return .onlyWhen true .outside (.yearBalance ans)
  | _,_ => none

theorem no_double_fuel (f : FuelUse) (h : properClaim f) :
    Marketplace.counted f + f.timelyClaimPayable6421 + f.timelyClaimPayable6427 =
      f.farm6420 + f.amount6421 + f.amount6427 := by
  simp only [properClaim,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Marketplace.separate_fuel_claims f h.1 h.2

theorem filing_exception (x : AlienBenefits) (failed : x.fullAccurateReturnQualifies=false) :
    ordinary874 x = (0,x.withheld31+x.withheld33+Marketplace.counted x.fuel) := by
  simp [ordinary874,survives874,failed]

theorem same_escrow_despite_disallowed_deduction (s : NonresidentSale) :
    nonresidentEscrow {s with currentStatePaymentItemizableDollars:=0}=nonresidentEscrow s := rfl

theorem foreign_sources_limit (q : ForeignBasket) :
   followingECI q ≤ q.beforeCreditConnectedTax ∧ followingECI q ≤ q.capUnder904OnlyECI ∧
   followingECI q ≤ q.eligibleECITaxesIncludingThatPortion-q.exceptForStatusForcedOnUSSource := by
   unfold followingECI; omega

def fuelAndWithholding (filed : Bool) : BenefitTest :=
  .deductionsAndCredits ⟨filed,2400,100,800,500,270,3800,⟨31,180,61,74,20⟩,33,47,120⟩

def twoShortYears (backup : Bool) : BenefitTest :=
  let d := Date.mk 2025 1 1
  .agentAlreadyPaid [d,⟨2025,8,1⟩] (if backup then .backup d else .chapter24 2025) 750

theorem backup_in_period_of_receipt :
   resolve (benefitRule "US:31") (twoShortYears true)=some (.periodCredit 20250101 750) ∧
   resolve (benefitRule "US:31") (twoShortYears false)=some (.periodCredit 20250801 750) :=
   by decide +kernel

theorem benefits_available (k : String) (x : BenefitTest) (v : BenefitResult) :
    resolve (benefitRule k) x=some v ↔ permits (benefitRule k) x v :=
  prescribed_effect (benefitRule k) x v
end TaxLaw.RealEstateLaw
