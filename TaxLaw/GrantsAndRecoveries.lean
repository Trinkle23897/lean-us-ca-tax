import TaxLaw.HomeConservation
import TaxLaw.CarryBenefit
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def powerIncentiveRows (e : ExclusionLaw.Effort) : List Finding :=
  let ok := ExclusionLaw.qualifiesDevice true e
  let d := e.grant.device
  let amount := fun p => amountIf (ok && p) e.grant.dollars
  [amount true,amount (d matches .thermal25600),amount (d matches .solar25600),
   amount (d matches .electricWind),amount (d matches .guidebookElectricFuelCell)]
def seismicExclusionRows (e : ExclusionLaw.Mitigation) : List Finding :=
  let c := e.claim
  let amount := ExclusionLaw.insured e
  let positive := amount.any (· > 0)
  [optionalAmount amount ++ reviewIf amount.isNone "Check start date and separate contents allocation.",
   amountIf positive e.onContents,amountIf (positive && c.insurance10087a) (c.amount-e.onContents),
   amountIf (positive && 2 ≤ c.units && c.units ≤ 10) (c.amount-e.onContents)]
structure ForestryAward where
  paidToLandowner : Bool
  program : Recovery.Forest
  costShare : Nat
  deriving Repr, ToJson, FromJson
def forestryAwardRows (x : ForestryAward) : List Finding :=
  let r := ExclusionLaw.forestShare (x.paidToLandowner,x.program,x.costShare)
  [amountIf true r.excluded,instructionIf (r.excluded > 0) "Omit the excluded payment when computing cost and deduction.",
   amountIf true r.omitBasisIncrease,amountIf true r.preventsDeduction]
structure BoundaryPayment where
  yearBeginning : Nat
  coveredForestServicePayment : Bool
  requires1078f2 : Bool
  federallyExcludibleAmount : Nat
  deriving Repr, ToJson, FromJson
def forestTravelRows (x : BoundaryPayment) : List Finding :=
  let ok := ExclusionLaw.forestWaters (x.yearBeginning,x.requires1078f2)
  [amountIf (x.coveredForestServicePayment && ok) x.federallyExcludibleAmount,
   instructionIf x.requires1078f2 "Disregard Pub. L. 98-369 §1078(f)(2).",countIf (x.yearBeginning ≥ 1985) x.yearBeginning]
structure UtilitySubsidy where
  received : California.Date
  customer : Recovery.Customer
  deriving Repr, ToJson, FromJson
def utilitySubsidyRows (x : UtilitySubsidy) : List Finding :=
  let ok := x.received.valid && 19970101 ≤ x.received.stamp
  let r := ExclusionLaw.power136 x.customer
  [amountIf ok r.excluded ++ amountIf ok r.preventsDeduction ++ amountIf ok r.preventsCredit ++
   amountIf ok r.reduceBasis,dateIf ok x.received]
structure BondTransferLanguage where
  exemptionForIssuanceTransferAndInterest : Bool
  gainOrLossFromBondSaleOrTransfer : Int
  deriving Repr, ToJson, FromJson
def bondTransferRows (x : BondTransferLanguage) : List Finding :=
  let ok := x.exemptionForIssuanceTransferAndInterest
  [balanceIf ok x.gainOrLossFromBondSaleOrTransfer,
   instructionIf ok "General issuance, transfer and interest exemption leaves the sale or transfer gain and loss rules applicable."]
def recoveredFirmCreditRows (item : SALT.RecoveredItem) : List Finding :=
  let r := SALT.consequences item
  let excluded := match r with | .excluded n => some n | .increaseTax _ => none
  let charge := match r with | .excluded _ => none | .increaseTax n => some n
  [optionalAmount excluded,optionalAmount charge ++
     instructionIf charge.isSome "Apply §111(b) and (c) to qualifying Part 11 credits, including surviving carryovers."]
theorem seismic_contents_beyond_ten_units :
    ExclusionLaw.insured (ExclusionLaw.seismic 10) = some 4000 ∧
    ExclusionLaw.insured (ExclusionLaw.seismic 11) = some 900 ∧
    (ExclusionLaw.forestShare (true,.usStewardship,800)).omitBasisIncrease = 800 ∧
    (ExclusionLaw.power136 ⟨true,true,false,800⟩).reduceBasis = 800 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
