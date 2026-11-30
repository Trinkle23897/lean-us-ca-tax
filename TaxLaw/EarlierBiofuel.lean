import TaxLaw.TransportIncentives
import TaxLaw.BusinessCreditOrder

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive AlcoholCategory where
  | mixture | pure | smallEthanol | secondGeneration
  deriving Repr, DecidableEq, ToJson, FromJson
inductive BioFeedstock where
  | recurringCellulosic | cultivatedAquatic | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AlcoholBase where
  | ethanol | otherAlcohol | nonAlcohol
  deriving Repr, DecidableEq, ToJson, FromJson

structure BioQuality where
  liquid : Bool
  base : AlcoholBase
  proofWithoutDenaturants : Nat
  fossilDerived : Bool
  feed : BioFeedstock
  epaRegistered : Bool
  waterAndSedimentBps : Nat
  ashBps : Nat
  acidThousandths : Nat
  soldForQualifyingRefining : Bool
  previouslyTakenAquaticFuel : Bool
  deriving Repr, ToJson, FromJson

def eligibleAlcohol (f : BioQuality) :=
  f.base != .nonAlcohol && f.proofWithoutDenaturants ≥ 150 && !f.fossilDerived
def aquaticException (f : BioQuality) :=
  f.feed == .cultivatedAquatic && f.soldForQualifyingRefining
def regularQuality (f : BioQuality) :=
  f.epaRegistered && f.waterAndSedimentBps ≤ 400 && f.ashBps ≤ 100 && f.acidThousandths ≤ 25000
def secondFeed (f : BioQuality) :=
  f.liquid && f.feed != .other && !f.previouslyTakenAquaticFuel &&
    (f.base == .nonAlcohol || f.proofWithoutDenaturants ≥ 150) &&
    (regularQuality f || aquaticException f)

/-- One separately identified component. Quantities and election reflect
    the applicable historical version. Treatment of concurrent components
    and uses in previous returns has already been resolved. -/
structure BioVintage where
  category : AlcoholCategory
  origination : Nat
  quality : BioQuality
  use : FuelBuyerUse
  soldToAnother : Bool
  producedHere : Bool
  usedHere : Bool
  madeByClaimant : Bool
  qualifiesAsMixtureOfFuel : Bool
  casualOffFarm : Bool
  previousRetailBlendCredit : Bool
  registered4101 : Bool
  boughtAndRedistilled : Bool
  smallCaps : ProducerLimits
  totalGallons : Nat
  includedDenaturants : Nat
  officialShortfallAllEarlierYears : Bool
  statutoryExciseSuspension : Bool
  overlappingExciseCents : Nat
  electedOut : Bool
  earlierUsesDollars : Nat
  diversion : Option FuelDiversion
  patrons : AgriculturalCooperative
  historicalPeriodMethodCapsQuantitiesAndElectionConfirmed : Bool
  deriving Repr, ToJson, FromJson

def bioKnown (q : BioVintage) :=
  q.historicalPeriodMethodCapsQuantitiesAndElectionConfirmed &&
    2001 ≤ q.origination && q.origination ≤ 2025 &&
    (!aquaticException q.quality || q.soldToAnother) &&
    (q.quality.base != .nonAlcohol || q.includedDenaturants == 0) &&
    50*q.includedDenaturants ≤ q.totalGallons
def earlyYears (q : BioVintage) :=
  2001 ≤ q.origination && q.origination ≤ 2011 && !q.statutoryExciseSuspension
def secondYears (q : BioVintage) := 2009 ≤ q.origination && q.origination ≤ 2024

-- Rates in hundredths of cents allow the historical low-proof table.
def alcoholBlender (q : BioVintage) (low : Bool) :=
  let y := q.origination
  if q.quality.base != .ethanol then (if low then 4500 else 6000)
  else if y ≤ 2002 then (if low then 3926 else 5300)
  else if y ≤ 2004 then (if low then 3852 else 5200)
  else if y ≤ 2008 then (if low then 3778 else 5100)
  else if low then 3333 else if q.officialShortfallAllEarlierYears then 5100 else 4500

def alcoholOffset (q : BioVintage) :=
  if earlyYears q && eligibleAlcohol q.quality then alcoholBlender q false else 0
def ethanolOffset (q : BioVintage) :=
  if earlyYears q && q.quality.base == .ethanol then 1000 else 0
def earlierBioRate (q : BioVintage) :=
  match q.category with
  | .mixture | .pure => alcoholBlender q (q.quality.proofWithoutDenaturants < 190)
  | .smallEthanol => 1000
  | .secondGeneration => 10100 - alcoholOffset q - ethanolOffset q

def useForProduction (q : BioVintage) :=
  q.use != .other && (q.use != .mixBusiness || (q.qualifiesAsMixtureOfFuel && !q.casualOffFarm))
def earnedAlcohol (q : BioVintage) :=
  let old := earlyYears q && eligibleAlcohol q.quality && (q.producedHere || q.usedHere)
  let farm := q.madeByClaimant && !q.boughtAndRedistilled
  bioKnown q && !q.electedOut &&
    match q.category with
    | .mixture => old && q.qualifiesAsMixtureOfFuel && !q.casualOffFarm && q.madeByClaimant
    | .pure => old && ((q.use == .burnBusiness && !q.previousRetailBlendCredit && !q.soldToAnother)
                 || (q.use == .retailToTank && q.soldToAnother))
    | .smallEthanol => old && q.quality.base == .ethanol && farm &&
        q.smallCaps.peakAnnualCapacity ≤ 60000000 && useForProduction q
    | .secondGeneration => secondYears q && q.producedHere && q.usedHere && farm &&
        secondFeed q.quality && q.registered4101 &&
        (useForProduction q || (aquaticException q.quality && q.soldToAnother))

def alcoholGallons (q : BioVintage) :=
  if !earnedAlcohol q then 0 else if q.category == .smallEthanol
    then min q.totalGallons (15000000-q.smallCaps.gallonsTakenBeforeLot) else q.totalGallons
def originalBio (q : BioVintage) :=
  DRD.ratio 1 10000 (earlierBioRate q * alcoholGallons q - 100*q.overlappingExciseCents)
def applicableDiversion (q : BioVintage) (d : FuelDiversion) :=
  match q.category with
  | .mixture => d.separated || d.nonfuel
  | .pure => q.soldToAnother && (d.mixed || d.nonfuel)
  | .smallEthanol | .secondGeneration => d.outsideSmallProducerUses
def bioBalance (q : BioVintage) : Nat :=
  if q.category == .secondGeneration then originalBio q - q.earlierUsesDollars else 0
def bioCreditLot (q : BioVintage) : Option CreditLot :=
  if !earnedAlcohol q || q.category != .secondGeneration || q.earlierUsesDollars > originalBio q
     || q.diversion.isSome || q.patrons.timelyPatronageElection then none
  else some {component := .c40,origin := q.origination,dollars := bioBalance q,
             firstCarryYear := max 2009 (q.origination-1)}

def oldBio (year : Nat) : BioVintage :=
  let f := BioQuality.mk true .nonAlcohol 0 false .recurringCellulosic true 400 100 25000 false false
  ⟨.secondGeneration,year,f,.burnBusiness,true,true,true,true,false,false,false,true,false,
    ⟨0,0⟩,1000,0,false,false,0,false,if year ≤ 2024 then 510 else 0,none,ordinaryCoop,true⟩

theorem residue_limit_and_last_vintage :
    originalBio (oldBio 2024) = 1010 ∧ originalBio (oldBio 2025) = 0 ∧
    (bioCreditLot (oldBio 2024)).map CreditLot.dollars = some 500 ∧
    originalBio {(oldBio 2024) with quality := {(oldBio 2024).quality with ashBps := 101}} = 0 ∧
    originalBio {(oldBio 2024) with quality :=
      {(oldBio 2024).quality with ashBps := 101,feed := .cultivatedAquatic,soldForQualifyingRefining := true}} = 1010 := by
  decide +kernel
end TaxLaw.BusinessCreditsLaw
