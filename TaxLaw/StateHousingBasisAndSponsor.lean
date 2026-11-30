import TaxLaw.SubsidizedCategories
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open FinancingLaw

structure HousingRounds where
  reviewedUnderAB2270 : Bool
  pool : PoolCA
  annual : Round
  extra : Supplement
  last : LastRound
  rural : Rural
  tied : Bool
  deriving Repr, ToJson, FromJson

structure OwnerCreditYear where
  holder : Holder
  site : LocalProject
  eligibility : EligibilityCA
  category : Incentives.Plan
  federalPeriodBegins : Nat
  basisAtFirstClose : Nat
  unclaimedProjectCeiling : Nat
  extraBasisAndComplianceYear : Option (Nat × Nat)
  highCost : HighCostBoost
  pending : PendingAward
  partnership : Sharing
  certification : AgencyProcess
  cash : Cash
  seniorSite : Older
  conversion : Risk
  program : HousingRounds
  priority : Preference
  remedies : Rights
  commencement : Transition
  federal42InForce : Bool
  assignment : Option Affiliate
  sale : Option Trade
  carryIn : Nat
  eligibleTax : Nat
  deriving Repr, ToJson, FromJson

def awardedHousingSchedule (next : Bool) (x : OwnerCreditYear) :=
  let e := {x.eligibility with
    existingAtRisk := convertible x.conversion, olderLowAppraisalEligible := elevated x.seniorSite}
  validateAward (next,false) (e,x.category)

def rateInHousingYear (r : List Nat) (n : Nat) : Nat :=
  if n == 0 then 0 else (r[n-1]?).getD 0

def stateHousingYears (x : OwnerCreditYear) := x.pending.taxYear+1-x.federalPeriodBegins

/-- One later increase, charged against the same unused project ceiling. -/
def increasedBasisCredit (r : List Nat) (x : OwnerCreditYear) : Nat :=
  match x.extraBasisAndComplianceYear with
  | none => 0
  | some (basis,start) =>
    if start < 2 || start > 30 then 0
    else DRD.ratio (rateInHousingYear r (stateHousingYears x+1-start)) 10000 basis

def housingComponents (next : Bool) (x : OwnerCreditYear) : Option (Nat × Nat) := do
  let r ← awardedHousingSchedule next x
  let initial := DRD.ratio (rateInHousingYear r (stateHousingYears x)) 10000 x.basisAtFirstClose
  let added := increasedBasisCredit r x
  return (min x.unclaimedProjectCeiling initial,min (x.unclaimedProjectCeiling-initial) added)

def buildingAwardCeiling (next : Bool) (x : OwnerCreditYear) : Option Nat :=
  (housingComponents next x).map (fun z => z.1+z.2)

def operatingHousingEdition (next : Bool) (x : OwnerCreditYear) :=
  x.federal42InForce && next == decide (2027 ≤ x.pending.taxYear)

def earlierHousingProgram (x : OwnerCreditYear) :=
  x.pending.taxYear ≤ 2025 || (x.pending.taxYear == 2026 && !x.program.reviewedUnderAB2270)

def issuedHousingCredit (next corp : Bool) (x : OwnerCreditYear) : Option Nat := do
  let access ← localAccess next x.site
  let high := enhanced next x.highCost
  let highCostArea := x.highCost.difficultyOrCensusTract || (next && x.highCost.designatedUnder42d5Bv)
  guard (operatingHousingEdition next x && access && (intended (!corp) x.holder).isSome &&
    !(farmRelease (earlierHousingProgram x) x.program.last).1 &&
    (!highCostArea || x.highCost.federalBasedOnExactly100Percent || high.2.1 || high.2.2) &&
    (!x.eligibility.receivesAdditional || (specialFunding x.program.extra).1) &&
    filedAgreement x.remedies.agreement && atApplication x.priority.atFiling &&
    x.federalPeriodBegins ≥ x.eligibility.inService &&
    x.federalPeriodBegins ≤ x.eligibility.inService+1 &&
    x.pending.taxYear ≥ x.federalPeriodBegins &&
    x.eligibility.inService == placedIntoService x.site.funding)
  let ceiling ← buildingAwardCeiling next x
  let p := {x.pending with
    provisionalPercentageTimesReservedBasis := min x.pending.provisionalPercentageTimesReservedBasis ceiling}
  let r ← reservation false p
  return DRD.ratio 1 10000 (min r.1 (ceiling*x.pending.purchasedOrAssignedShareBP))

def housingSaleEffect (x : OwnerCreditYear) :=
  x.sale.bind (tradeReport (earlierHousingProgram x,false))

def retainedHousingCredit (next corp : Bool) (x : OwnerCreditYear) : Option Nat := do
  let gross ← issuedHousingCredit next corp x
  let sold ← match x.sale with
    | none => some 0
    | some _ => (housingSaleEffect x).map (·.soldWithSellerOnlyLiabilityAndBuyerUse)
  let transferred ← match x.assignment with
    | none => some 0
    | some a => if corp then (affiliateShare a).map Prod.snd else none
  guard (sold+transferred ≤ gross)
  return gross-sold-transferred

def tenantCreditUse (next corp : Bool) (x : OwnerCreditYear) : Option (Nat × Nat) :=
  if !x.federal42InForce then some (carryState (x.carryIn,x.eligibleTax)) else
    (retainedHousingCredit next corp x).map fun n => carryState (x.carryIn+n,x.eligibleTax)

def ownerClaimInCalifornia (next corp : Bool) : OwnerCreditYear :=
  let year := if next then 2027 else 2025
  let owner := if corp then Holder.ordinaryCompany else .individual
  let pending := {amountPending none with taxYear := year, purchasedOrAssignedShareBP := 10000}
  let e := {exampleAward.1 with inService := year, initialAllocation := year}
  let rounds : HousingRounds := ⟨next,testPool year,⟨true,2,false,true,false,year,60,true,true,true,true⟩,
    ⟨year,true,false,false,true,110,false,true,false,false⟩,⟨false,true,0,false⟩,⟨2000000,400000,0,true,true⟩,false⟩
  let rights := {affectedOccupant true with defaultUnderAgreement := false, irsDeterminationFails42g := false}
  ⟨owner,exampleRoute next,e,exampleAward.2,year,850000,125000,none,
    ⟨false,false,true,false,false,false,year,900000,125000,false⟩,pending,
    ⟨year,year,year,false,false,false,0,false,year+9⟩,⟨false,false,false,true,true,true,true⟩,
    ownerCash 1,⟨0,false,false,0,0,0,false,false⟩,
    {risk .housing202 with multifamilyRental := false},rounds,{sitePreference with atRiskOfConversion := false},
    rights,⟨false,false,year,true,false,false,year⟩,true,none,none,5000,30000⟩
end TaxLaw.CorporateEarningsLaw
