import TaxLaw.MarketAllowanceDates
import TaxLaw.IndustrialCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ChipOwner where
  | taxpayer | partnership | sCorporation
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One placed-in-service property, exclusive cost categories. Progress
    expenditures claimed before service need a separate credit reconciliation. -/
structure FoundryInvestment where
  started : Date
  service : Date
  basis : Nat
  throughAugust92022 : Nat
  officeAdministrationOrUnrelated : Nat
  rehab47 : Nat
  domesticSemiconductorOrEquipmentFacility : Bool
  tangible : Bool
  depreciable : Bool
  builtByTaxpayer : Bool
  acquiredOriginalUse : Bool
  integral : Bool
  building : Bool
  foreignEntityOfConcern : Bool
  applicableTransaction : Bool
  ordinaryBasisAndNoProgressClaims : Bool
  owner : ChipOwner
  ownerElects : Bool
  requiredFormsAndRegistration : Bool
  originalDue : Date
  extendedDue : Date
  filed : Date
  totalGbcLessAllowedUnder38 : Nat
  paymentActuallyReceivedOrTreatedAsMade : Nat
  treasuryExcessDetermination : Bool
  treasuryReasonableCause : Bool
  mirrorCodeWithoutAdoption : Bool
  deriving Repr, ToJson, FromJson

def chipExcluded (x : FoundryInvestment) :=
  (if x.started.year < 2023 then x.throughAugust92022 else 0) +
    x.officeAdministrationOrUnrelated+x.rehab47
def chipTaxpayer (x : FoundryInvestment) := !x.foreignEntityOfConcern && !x.applicableTransaction
def chipProperty (x : FoundryInvestment) :=
  x.domesticSemiconductorOrEquipmentFacility && x.tangible && x.depreciable &&
    (x.builtByTaxpayer || x.acquiredOriginalUse) && x.integral
def foundryKnown (x : FoundryInvestment) :=
  x.ordinaryBasisAndNoProgressClaims && chipExcluded x ≤ x.basis && x.started.valid &&
    x.service.valid && x.started.stamp ≤ x.service.stamp
def semiInvestment (x : FoundryInvestment) :=
  Production.Semi.mk x.service x.started (x.basis-chipExcluded x) (chipProperty x && chipTaxpayer x)
def foundryCredit (y : Nat) (x : FoundryInvestment) :=
  let c := semiInvestment x
  if foundryKnown x && x.service.year == y && Production.validChip c then
    DRD.ratio (Production.chipRate x.service) 100 c.basisExcludingPriorCostsAndOffices else 0

def paymentElection (x : FoundryInvestment) :=
  x.ownerElects && x.requiredFormsAndRegistration && !x.mirrorCodeWithoutAdoption &&
    x.filed.valid && x.originalDue.valid && x.extendedDue.valid &&
    x.originalDue.stamp ≤ x.extendedDue.stamp && x.filed.stamp ≤ x.extendedDue.stamp &&
    civilDay x.filed ≥ civilDay ⟨2022,8,9⟩ + 270

def electiveChipPayment (x : FoundryInvestment) :=
  let credit := foundryCredit 2025 x
  if paymentElection x then
    if x.owner == .taxpayer then min credit x.totalGbcLessAllowedUnder38 else credit
  else 0

theorem direct_payment_fits_credit (x : FoundryInvestment) :
    electiveChipPayment x ≤ foundryCredit 2025 x := by
  unfold electiveChipPayment
  split <;> simp_all
  split <;> omega

def chipExcess (x : FoundryInvestment) :=
  if x.treasuryExcessDetermination then x.paymentActuallyReceivedOrTreatedAsMade-foundryCredit 2025 x else 0
def excessSurcharge (x : FoundryInvestment) :=
  if x.treasuryReasonableCause then 0 else DRD.ratio 1 5 (chipExcess x)

def foundryRows (x : FoundryInvestment) : CreditRows :=
  let k := foundryKnown x
  let credit := foundryCredit 2025 x
  let elect := k && paymentElection x
  let entity := x.owner != .taxpayer
  let partnership := elect && x.owner == .partnership
  let payment := electiveChipPayment x
  let paid := if x.originalDue.stamp > x.filed.stamp then x.originalDue else x.filed
  let determination := k && x.treasuryExcessDetermination
  let excess := chipExcess x
  [[money k credit,clause (x.service.year == 2025) False (.rateBps 2500),
    note true "35 percent first applies to service after December 31, 2025."],
   [money (k && x.service.year == 2025 && Production.validChip (semiInvestment x)) (x.basis-chipExcluded x),
    note (x.started.year < 2023) "Retain construction basis arising after August 9, 2022."],
   [note (chipProperty x) "Qualified property."],
   [note x.tangible "Tangible."],
   [note x.depreciable "Depreciable or amortizable in lieu of depreciation."],
   [note (x.builtByTaxpayer || x.acquiredOriginalUse) "Construction or original use qualifies."],
   [note x.builtByTaxpayer "Constructed, reconstructed or erected by taxpayer."],
   [note x.acquiredOriginalUse "Acquired for original use by taxpayer."],
   [note x.integral "Integral to facility."],
   [note (x.building && chipProperty x) "Include qualifying structure and components."],
   [money k x.officeAdministrationOrUnrelated],
   [note x.domesticSemiconductorOrEquipmentFacility "Primary purpose is semiconductor or manufacturing equipment production."],
   [money k x.rehab47],
   [clause (!k) False (.review "Check dates and basis. Compute progress expenditures and related adjustments under former §46(c)(4), (d).")],
   [note (chipTaxpayer x) "Eligible taxpayer."],
   [money x.foreignEntityOfConcern 0],
   [money x.applicableTransaction 0],
   [money (elect && !entity) payment, note (elect && !entity) "Net payment after credit use against the tax liability."],
   [note elect "Election operates for the year."],
   [note (elect && entity) "Property owner elects at entity level."],
   [money (elect && entity) payment],
   [money (elect && entity) 0, note (elect && entity) "Zero before allocating credits."],
   [money (elect && entity) credit, note (elect && entity) "Exempt income under §§705 and 1366."],
   [note partnership "Allocate by otherwise applicable distributive credit shares."],
   [note entity "Partner or shareholder cannot elect separately."],
   [clause elect False (.date x.extendedDue), note elect "Irrevocable election on a timely return."],
   [clause (elect && !entity) False (.date paid)],
   [note (elect && entity) "Treat entity payment as refund for 31 USC §1324."],
   [note x.requiredFormsAndRegistration "Pre-filing registration and required information supplied."],
   [money determination (excess+excessSurcharge x), note determination "Increase chapter 1 tax in determination year."],
   [money determination excess],
   [money determination (excessSurcharge x)],
   [note (determination && x.treasuryReasonableCause) "Waive only the 20 percent addition."],
   [money determination excess],
   [money determination x.paymentActuallyReceivedOrTreatedAsMade],
   [money determination credit],
   [money elect 0, note elect "No credit left to carry. Treat credit as allowed for other purposes."],
   [note x.mirrorCodeWithoutAdoption "Possession did not adopt elective payment."],
   [money elect credit, note elect "Section 50 full basis reduction and recapture apply."],
   [money (elect && !entity) payment],
   [money (elect && entity) payment],
   [note elect "Apply Treasury guidance."],
   [note partnership "Determine distributive exempt income under the regulations."],
   [money elect (credit-payment), note elect "Amount already absorbed, after netting under §1.48D-6."],
   [money (x.started.valid && x.started.stamp > 20261231) 0]]

def foundry (who : ChipOwner) : FoundryInvestment :=
  ⟨⟨2022,2,10⟩,⟨2025,12,31⟩,150000,15000,30000,5000,true,true,true,true,false,
   true,true,false,false,true,who,true,true,⟨2026,4,15⟩,⟨2026,10,15⟩,⟨2026,7,12⟩,
   8000,27000,true,false,false⟩

theorem chip_transition_and_payment :
    foundryCredit 2025 (foundry .taxpayer) = 25000 ∧
    foundryCredit 2026 {(foundry .taxpayer) with service := ⟨2026,1,1⟩} = 35000 ∧
    electiveChipPayment (foundry .taxpayer) = 8000 ∧
    electiveChipPayment (foundry .partnership) = 25000 ∧
    excessSurcharge (foundry .partnership) = 400 ∧
    chipExcess {(foundry .partnership) with treasuryReasonableCause := true} = 2000 := by decide +kernel

inductive InvestmentClaims where
  | newMarkets (facts : MarketIssue)
  | manufacturingPlant (facts : FoundryInvestment)
  deriving Repr, ToJson, FromJson
def investmentClaimsPlan : InvestmentClaims → Plan CreditEffect
  | .newMarkets x => ⟨"US:45D", marketRows x⟩
  | .manufacturingPlant x => ⟨"US:48D",foundryRows x⟩
abbrev investmentClaimsRule := readPlan investmentClaimsPlan
theorem investmentClaims_cases (k : String) (x : InvestmentClaims) (v : Judgments CreditEffect) :
    resolve (investmentClaimsRule k) x = some v ↔ permits (investmentClaimsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
