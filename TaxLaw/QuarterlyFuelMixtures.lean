import TaxLaw.EndedFuelProduction
import TaxLaw.FuelRecoveries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure AviationSale where
  lot : JetBlend
  /-- Test the same gallons ignoring §45Z(a)(1)(A), even if a
      different taxpayer produced the fuel. -/
  allowable45ZIgnoring1A : Bool
  claimPaidOrAllowedAtJuly4Cents : Nat
  deriving Repr, ToJson, FromJson

def qualifyingAviation (q : AviationSale) : SpecialExcise.AviationMix :=
  ⟨q.lot.saleOrUse,qualifiedAviationBlend q.lot,q.lot.certifiedReductionPercent,
    q.lot.eligiblePortionGallons,q.allowable45ZIgnoring1A,decide (q.claimPaidOrAllowedAtJuly4Cents > 0)⟩

def safExciseCents (q : AviationSale) :=
  if SpecialExcise.mixture (qualifyingAviation q) then
    let gross := q.lot.eligiblePortionGallons * oldAirRate q.lot
    if q.allowable45ZIgnoring1A then min gross q.claimPaidOrAllowedAtJuly4Cents else gross
  else 0

-- Credits that expired before 2025 can still create a tax on
-- subsequent separation or nonfuel use of a previously credited lot.
inductive DivertedBlend where
  | alcohol (containsEthanol secretary51Determination : Bool)
  | biodiesel
  deriving Repr, ToJson, FromJson

structure MixtureDiversion where
  blend : DivertedBlend
  originallyCreditedSale : Date
  diversion : Date
  separated : Bool
  usedOtherThanFuel : Bool
  affectedGallons : Nat
  originalCreditConfirmed : Bool
  deriving Repr, ToJson, FromJson

def priorMixtureRate (q : MixtureDiversion) :=
  match q.blend with
  | .alcohol ethanol determination =>
    if q.originallyCreditedSale.year < 2005 || q.originallyCreditedSale.year > 2011 then 0
    else if !ethanol then 60
    else if q.originallyCreditedSale.year < 2009 || determination then 51 else 45
  | .biodiesel => if 2009 ≤ q.originallyCreditedSale.year && q.originallyCreditedSale.year ≤ 2024 then 100 else 0

def misuseCents (q : MixtureDiversion) :=
  if q.originalCreditConfirmed && q.diversion.valid2025 && (q.separated || q.usedOtherThanFuel)
  then q.affectedGallons * priorMixtureRate q else 0

structure FuelQuarter where
  quarter : Nat
  gross4081LiabilityCents : Nat
  aviationSales : List AviationSale
  diversions : List MixtureDiversion
  distinctGallonsAnnualVersionsAndPriorOffsetsChecked : Bool
  deriving Repr, ToJson, FromJson

def quarterOfDate (d : Date) := (d.month-1)/3+1
def eligibleExcise (x : FuelQuarter) := (x.aviationSales.map safExciseCents).sum
def offsets4081 (x : FuelQuarter) := min (eligibleExcise x) x.gross4081LiabilityCents
def previous4081 (x : FuelQuarter) := (x.aviationSales.map (·.lot.benefitFromExciseCents)).sum
def totalDiversion (x : FuelQuarter) := (x.diversions.map misuseCents).sum

def fuelQuarterKnown (x : FuelQuarter) :=
  let included := fun (d : Date) => d.valid2025 && quarterOfDate d == x.quarter
  x.distinctGallonsAnnualVersionsAndPriorOffsetsChecked && 1 ≤ x.quarter && x.quarter ≤ 4 &&
    x.aviationSales.all (fun q => included q.lot.saleOrUse && q.lot.coordinationAndPriorUsesConfirmed &&
      q.lot.amountAlreadyUsed == 0 && q.lot.benefitFromExciseCents ≤ safExciseCents q &&
      q.claimPaidOrAllowedAtJuly4Cents ≤ q.lot.benefitFromExciseCents &&
      (q.claimPaidOrAllowedAtJuly4Cents == 0 || q.lot.saleOrUse.stamp < 20250704)) &&
    x.diversions.all (fun q => q.originallyCreditedSale.valid && included q.diversion &&
      q.originalCreditConfirmed && priorMixtureRate q > 0) &&
    previous4081 x ≤ offsets4081 x

-- Only the offset survives. §6427(e)(6)(E) and §40B(h) end in
-- 2024, so a 2025 excess is neither a §6427 payment nor a §34 claim.
structure FuelAccount where
  allowableOffset : Nat
  additionalOffset : Nat
  remaining4081 : Nat
  expiredExcess : Nat
  misuseTax : Nat
  deriving Repr, DecidableEq, ToJson

def form720Fuel (x : FuelQuarter) : Option FuelAccount :=
  if !fuelQuarterKnown x then none else
    let n := offsets4081 x
    some ⟨n,n-previous4081 x,x.gross4081LiabilityCents-n,eligibleExcise x-n,totalDiversion x⟩

theorem no_duplicate_saf_offset (x : FuelQuarter) (b : FuelAccount) (h : form720Fuel x = some b) :
    b.additionalOffset + previous4081 x = b.allowableOffset ∧
    b.allowableOffset + b.remaining4081 = x.gross4081LiabilityCents ∧
    b.allowableOffset + b.expiredExcess = eligibleExcise x := by
  unfold form720Fuel at h
  split at h
  · contradiction
  · simp only [Option.some.injEq] at h
    subst b
    have bd : previous4081 x ≤ offsets4081 x := by
      simp [fuelQuarterKnown] at *
      grind
    simp only [offsets4081] at *
    omega

def fuelSold (month day : Nat) (overlap paid : Bool) : AviationSale :=
  let k := {priorAirBlend 2025 70 with
    saleOrUse := ⟨2025,month,day⟩,amountAlreadyUsed := 0,benefitFromExciseCents := if paid then 100000 else 0}
  ⟨k,overlap,k.benefitFromExciseCents⟩

def thirdQuarterFuel : FuelQuarter :=
  ⟨3,125000,[fuelSold 9 30 false false],
    [⟨.biodiesel,⟨2024,12,14⟩,⟨2025,7,1⟩,true,false,124,true⟩],true⟩

theorem staggered_aviation_deadlines :
    safExciseCents (fuelSold 7 3 true true) = 100000 ∧
    safExciseCents (fuelSold 7 3 true false) = 0 ∧
    safExciseCents (fuelSold 7 4 true true) = 0 ∧
    safExciseCents (fuelSold 10 1 false false) = 0 ∧
    form720Fuel thirdQuarterFuel = some ⟨125000,125000,0,20000,12400⟩ := by decide +kernel

end TaxLaw.BusinessCreditsLaw
