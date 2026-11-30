import TaxLaw.MarketLimitsOnCost
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RegularHabitat where
  acresTimes100 : Nat
  years : Nat
  governmentPartyStateOrFederal : Bool
  nativeMigratoryAndNativePasture : Bool
  federalWaterfowlWaterByContract : Bool
  deriving Repr, ToJson, FromJson
def ordinaryHabitat (h : RegularHabitat) :=
  RestrictedLand.habitat h.acresTimes100 h.years h.governmentPartyStateOrFederal
    h.nativeMigratoryAndNativePasture h.federalWaterfowlWaterByContract false
inductive EasementGrant where
  | municipal51050 | municipalOrNonprofit51070 | parkDistrict5500 | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive HabitatAuthority where | stateOrSubdivision | federal | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure ScenicInstrument where
  cityOrCounty6950 : Bool
  publicOpenPreserved6954 : Bool
  initialYears : Nat
  mutualExtension : Bool
  automaticAnnualUnlessNotice : Bool
  cancellationAndFee51281 : Bool
  deriving Repr, ToJson, FromJson
def scenicTerm (s : ScenicInstrument) :=
  s.initialYears≥10 && (s.mutualExtension || s.automaticAnnualUnlessNotice)
def scenicRight (s : ScenicInstrument) := s.cityOrCounty6950 && s.publicOpenPreserved6954 && scenicTerm s
inductive GroundUse where
  | williamson (withinPreserve : Bool)
  | earlyAgreement (withinPreserve : Bool) (session1969Adjourned : Date) (atLeastSubstantiallySimilar : Bool)
  | scenic (agreement : ScenicInstrument)
  | openEasement (under : EasementGrant) (acquired : Date)
  | habitat (agreement : RegularHabitat)
  | conservation10211 | governmentHabitat (authority : HabitatAuthority)
  | urban51040_3 | historical50280 (qualifiedSite50280_1 : Bool)
  | other
  deriving Repr, ToJson, FromJson
structure LandInstrument where
  use : GroundUse
  signed : Date
  accepted : Date
  recorded : Date
  priorProposalOrReferral : Option Date
  lien : Date
  effective : Bool
  deriving Repr, ToJson, FromJson
def insidePreserve : GroundUse → Bool
  | .williamson b | .earlyAgreement b .. => b
  | _ => false
def williamsonContract : GroundUse → Bool | .williamson _ => true | _ => false
def earlyLandAgreement (x : LandInstrument) :=
  if let .earlyAgreement _ day similar := x.use then
    similar && day.valid && x.signed.valid && x.signed.stamp<(California.Statute.plusDays 61 day).stamp
  else false
def scenicTerms : GroundUse → Option ScenicInstrument | .scenic a => some a | _ => none
def openSpaceGrant : GroundUse → Bool
  | .openEasement kind d => d.valid && (kind == .parkDistrict5500 ||
    (kind == .municipal51050 && d.stamp<19750101) || (kind == .municipalOrNonprofit51070 && d.stamp>19750101))
  | _ => false
def identifiedHabitat : GroundUse → Bool | .habitat h => ordinaryHabitat h | _ => false
def officialHabitat : GroundUse → Bool | .governmentHabitat h => h != .none | _ => false
def conservationRight : GroundUse → Bool | .conservation10211 => true | _ => false
def urbanAgriculture : GroundUse → Bool | .urban51040_3 => true | _ => false
def listedOpenSpace (x : LandInstrument) :=
  let s := x.use
  (insidePreserve s && (williamsonContract s || earlyLandAgreement x)) || (scenicTerms s).any scenicRight ||
    openSpaceGrant s || officialHabitat s || identifiedHabitat s || conservationRight s
def usualRestriction (x : LandInstrument) :=
  let k := x.use
  let scenic := if (scenicTerms k).any scenicRight then some x.signed else none
  listedOpenSpace x && RestrictedLand.listedRestriction (williamsonContract k) (earlyLandAgreement x)
    scenic (openSpaceGrant k) (identifiedHabitat k)
def recordedForLien (x : LandInstrument) :=
  x.effective && RestrictedLand.signed x.signed x.accepted x.recorded x.lien
def openLandForLien (x : LandInstrument) :=
  let k := x.use
  let planned := williamsonContract k || openSpaceGrant k || (scenicTerms k).isSome
  let due := Date.mk (x.lien.year-1) 10 15
  recordedForLien x && (usualRestriction x || conservationRight k) &&
    (!planned || x.priorProposalOrReferral.any (fun d => d.valid && d.stamp≤due.stamp))
def historicForLien (x : LandInstrument) :=
  if let .historical50280 yes := x.use then recordedForLien x && yes else false
inductive HabitatLife where
  | waterfowl | wildMammalFishOrBird | reptile | amphibian | insect | plant | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure OpenClassification where
  instrument : LandInstrument
  cropCycle : Bool
  timberRotation : Bool
  organism : HabitatLife
  listedAndProtectedStateOrFederal : Bool
  endangeredThreatenedRareCandidate : Bool
  deriving Repr, ToJson, FromJson
def listedLandRows (src : String) (p : OpenClassification) : Plan RegionalEffect :=
  let x := p.instrument
  let k := x.use
  let s := scenicTerms k
  let scenic := s.any scenicRight
  let standard := usualRestriction x
  let preserve := insidePreserve k
  let contract := williamsonContract k
  let agreement := earlyLandAgreement x
  let grant := openSpaceGrant k
  let wet := identifiedHabitat k
  let conservation := conservationRight k
  let yes := parcelTest
  match src with
  | "421" => ⟨src,[regionalRow true "Open-space definitions.",yes preserve,yes contract,yes agreement,yes scenic,
      yes (s.any scenicTerm),yes (s.any (·.mutualExtension)),yes (s.any (·.automaticAnnualUnlessNotice)),
      regionalRow scenic "Early termination only under prescribed cancellation and fee provisions." ++
        yes (scenic && s.any (·.cancellationAndFee51281)),
      yes grant,yes wet ++ regionalRow (officialHabitat k) "Separate 423.8 enrollment without acreage floor.",
      yes (listedOpenSpace x),yes (preserve && (contract || agreement)),yes scenic,yes grant,yes (wet || officialHabitat k),
      yes (p.cropCycle && !p.timberRotation),yes (p.organism != .other),
      yes (p.listedAndProtectedStateOrFederal && p.endangeredThreatenedRareCandidate)]⟩
  | "421.5" => ⟨src,[regionalRow true "Additional article definitions.",yes conservation,
      regionalRow conservation "Agricultural conservation easement land counts as open space."]⟩
  | _ => ⟨src,[regionalRow standard "Enforceably restricted under 422.",yes (standard && contract),
      yes (standard && agreement),yes (standard && scenic),yes (standard && grant),yes (standard && wet),
      regionalRow (!standard) "Outside closed 422 list. Consider specific 422.5, 422.7 and 423.8 provisions."]⟩
structure UrbanLand where
  instrument : LandInstrument
  published : Date
  latestCaliforniaIrrigatedDollars : Nat
  acresTimes100 : Nat
  ordinary110 : Nat
  unrestricted110_1 : Nat
  deriving Repr, ToJson, FromJson
def urbanLandValue (x : UrbanLand) :=
  min (x.acresTimes100*x.latestCaliforniaIrrigatedDollars) (min x.ordinary110 x.unrestricted110_1)
def urbanLandRows (src : String) (x : UrbanLand) : Plan RegionalEffect :=
  let contract := urbanAgriculture x.instrument.use && recordedForLien x.instrument
  let rate := x.published.valid && x.published.stamp≤x.instrument.lien.stamp
  ⟨src,[regionalRow contract "Enforceably restricted open space for this section.",
    regionalAmount (contract && rate) (x.acresTimes100*x.latestCaliforniaIrrigatedDollars) ++
      seek (contract && !rate) "Verify latest USDA NASS price as of lien.",
    regionalAmount (contract && rate) (urbanLandValue x),
    regionalRow true "Post published value online then supply county assessors by annual deadline." ++
      dueOn x.published.valid (California.Statute.plusDays 30 x.published) ++ dueOn true ⟨x.instrument.lien.year,1,1⟩]⟩
def restrictedSite (k : GroundUse) : LandInstrument :=
  ⟨k,⟨2024,8,31⟩,⟨2024,9,26⟩,⟨2024,10,20⟩,some ⟨2024,9,2⟩,⟨2025,1,1⟩,true⟩
def cityGarden : UrbanLand := ⟨restrictedSite .urban51040_3,⟨2024,8,2⟩,20200,175,4500000,3200000⟩
theorem urban_and_referral_caps :
    urbanLandValue cityGarden = 3200000 ∧
    openLandForLien (restrictedSite (.williamson true)) = true ∧
    openLandForLien {(restrictedSite (.williamson true)) with priorProposalOrReferral := some ⟨2024,10,16⟩} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
