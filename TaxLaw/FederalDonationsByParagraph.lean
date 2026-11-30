import TaxLaw.StudentsTravelAndSpecialGifts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity

/-- Subsection tests for a representative transfer and independently
    established annual totals. Special proof fields apply only to that
    particular transfer. For a validated 2025 return use donorHousehold. -/
structure DonationFile where
  taxpayer : YearOfCharity
  business : CompanyGiving := default
  property : PropertyUse := {}
  inventory : InventoryClaim := inactiveInventory
  trust : TrustDeduction := {}
  policy : PersonalBenefitPolicy := {}
  vehicle : VehicleEvidence := {}
  valuation : ValuationFile := {}
  land : EasementEvidence := {}
  inKind : GiftsInKind := {}
  pupil : PupilSupport := {}
  special : SpecialOutlays := {}
  intellectual : EarningsFromIP := {}
  fractional : FractionalInterest := {}
  references : List GiftReference := []
  deriving Repr,ToJson,FromJson

def giftParts (x : DonationFile) :=
  let p := x.taxpayer
  let g := p.gift
  [inYearOfDonation p, individualGiftBases p, corporateCeilings p x.business,
   recipientConditions p (boardAndStudy x.pupil>0),individualCarry p,corporateCarryRows p x.business,
   reductions170 p x.property,inventoryClaimLines p x.property x.inventory,qualifiedAndSold p x.property,
   interestRestrictions g x.trust (vehicleClaim x.vehicle),premiumDisallowance x.policy,
   form8283Checks g x.property x.vehicle x.valuation,vehicleRows g x.vehicle,
   papersAndNature g x.land x.property x.inKind x.valuation,historicChecks x.land,hostedPupil x.pupil,
   conservationTests x.land,passThroughTests x.land,travelAndAdmission x.special,
   donatedIP p x.property x.intellectual,sanctionedSupport p x.special,fractionalRows x.fractional,
   outsideItemization p,giftReferences x.references]

def giftRows170 (x : DonationFile) := (giftParts x).flatten

theorem gift_subsection_sizes (x : DonationFile) :
    (giftParts x).map List.length =
      [6,52,21,15,10,4,12,39,24,29,25,20,25,28,8,8,43,22,10,17,8,18,3,9] := rfl

def advisorAnalysis (ack : Bool) : DonationFile :=
  let g := fundGift ack
  let e := fundCase ack
  let q := {ordinaryGiftFacts 2025 0 with gift:=g,qualifiedCurrentAmountsByLimit:=groups false e.us [g]}
  {taxpayer:=q,property:={longGain:=54500},valuation:={similarClaims:=[60000]}}

def donorHousehold (h : Personal.Input) (s : Ledger) :=
  if h.donations?.isSome then none else
    (Personal.calculate {h with donations? := some s}).toOption

def advisedAnnualTotals (ack : Bool) :=
  (donorHousehold Cases.baseline (fundCase ack)).map fun r =>
    (r.federal.line.deduction,r.california.deduction,r.netTax)

theorem control_reaches_both_returns :
    amount (currentPercentages (advisorAnalysis false).taxpayer) = 0 ∧
    amount (currentPercentages (advisorAnalysis true).taxpayer) = 30000 ∧
    advisedAnnualTotals false = some (15750,30000,16286) ∧
    advisedAnnualTotals true = some (30000,30000,13151) := by decide +kernel

theorem capital_before_public_cash_floor :
    let r := floor170 2026 100000 { cash:=6000,capital:=450,privateGain:=100 }
    r.privateGain=200*100 ∧ r.capital=200*400 ∧ r.cash=0 := by decide

end TaxLaw.IncomeDeductionsLaw
