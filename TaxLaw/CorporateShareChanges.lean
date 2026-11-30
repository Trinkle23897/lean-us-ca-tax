import TaxLaw.EmployeeShareChanges
import TaxLaw.DividendBeforeSale

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
open ReplacementLaw (adjustStock)

structure CorporateDistribution where
  facts : DividendFacts
  transferredBasisToHolder : Bool := false
  transferredBasisFromHolder : Bool := false
  declarationAnnouncementAgreementDays : List Nat := []
  sameInterestEntireExistence : Bool := false
  externalEarnings : Bool := false
  externalAssetGain : Bool := false
  inconsistent : Bool := false
  partialLiquidation : Bool := false
  causedByOption : Bool := false
  exchange356 : Bool := false
  dividendsDuringPeriod : Nat := 0
  dividendsAtStatedRate : Nat := 0
  annualDividend : Nat := 0
  liquidationPreference : Nat := 0
  arrearsOnAcquisition : Bool := false
  disqualifiedByRate : Bool := false
  byExcessPrice : Bool := false
  deriving Repr, ToJson, FromJson

namespace CorporateDistribution
-- Supporting inputs explain the selected paragraph. The holding-period,
-- group, IRR and disqualification findings for this dividend are in facts.
def result (x : CorporateDistribution) : Option (Nat × Nat) :=
  match adjustStock false x.facts with
  | some (.adjust _ basis _ gain _) => some (basis,gain)
  | some .unchanged => some (x.facts.currentBasis,0)
  | _ => none

def lines (x : CorporateDistribution) : List EstimateLine :=
  let d := x.facts
  let D := grossDividend false d
  let drd := d.allowed243or245or245A
  let n := D-(d.grossInclusion-drd)
  let dates := (d.exDay,D)::d.otherExDates
  let p := peak dates d.exDay 85
  let a := peak dates d.exDay 365
  let mark := d.electedProvenValueDayBefore
  let short := p*(if d.preferred then 20 else 10)≥mark.getD d.currentBasis
  let annual := 5*a>mark.getD d.basisWithout1059
  let has := d.corporateRecipient
  let answer := adjustStock false d
  let change := match answer with | some (.adjust ..) => true | _ => false
  let qualified := d.heldFromInceptionNoOutsideEarningsConsistentWithPurpose
  let outside := x.externalEarnings || x.externalAssetGain
  let redemption := d.redemptionPartialLiquidationOrNonProRata
  let option304 := d.optionsOr304CausedDividend
  let preferred := preferredProtection d
  let bad := d.decliningRateOrExcessIssuePriceOrAvoidanceStructure
  let structureTest := bad && !x.disqualifiedByRate && !x.byExcessPrice
  let capital := min d.currentBasis x.liquidationPreference
  let b := baseLine (has && answer.isSome)
  let t := metTest
  [t change ++ missingEstimate (has && answer.isNone) "Check applicable exclusions, deductions and stock terms.",
   knownDollars (x.result.map Prod.fst),knownDollars (x.result.map Prod.snd),t has,b n,b D,b (D-n),
   b (d.grossInclusion-drd),b d.grossInclusion,b drd,t has,t short,
   rateAtRow has (if d.preferred then 5 else 10) 100,t d.preferred,t (!d.preferred),
   b p,t has,numbers has 85,b p,b a,t has,numbers has 365,t annual,
   t (x.transferredBasisFromHolder || x.transferredBasisToHolder),t x.transferredBasisFromHolder,t x.transferredBasisToHolder,
   knownDollars mark,t has,numbers change d.exDay,b (d.distributedFMV-d.sec301b2),
   t d.overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement,numbers has d.exDay,
   numbers (!x.declarationAnnouncementAgreementDays.isEmpty)
     (x.declarationAnnouncementAgreementDays.foldl min (x.declarationAnnouncementAgreementDays.headD 0)),
   t qualified,t qualified,t (!outside),t (x.sameInterestEntireExistence && !outside),t x.sameInterestEntireExistence,
   t (!outside),t x.externalEarnings,t x.externalAssetGain,t (!x.sameInterestEntireExistence),t x.inconsistent,
   t (forced d),t (redemption || option304),t (redemption && x.partialLiquidation),t (redemption && !x.partialLiquidation),
   t option304,t (option304 && x.causedByOption),t (option304 && !x.causedByOption),
   taxLine (redemption || option304) "Apply regardless of holding period." ++ taxLine option304 "Count only redeemed basis.",
   t x.exchange356,t d.qualifying243NoOutsideGroupEarnings,t outside,t x.externalEarnings,t x.externalAssetGain,
   t preferred,t (preferred && d.overFiveYears),
   baseLine (preferred && d.disposed && !d.overFiveYears) d.excessOverStatedLessEarlierReductions,
   baseLine preferred x.dividendsDuringPeriod,baseLine preferred x.dividendsAtStatedRate,t d.preferred,
   t d.actualRateAtMost15,baseLine d.preferred x.dividendsDuringPeriod,baseLine d.preferred capital,
   rateAtRow (d.preferred && capital>0) x.annualDividend capital,
   t d.preferred,t preferred,t d.fixedAtLeastAnnualNoArrearsWhenAcquired,t (!x.arrearsOnAcquisition),
   t (!d.actualRateAtMost15),t d.overFiveYears,t (d.preferred && bad),t bad,
   t (bad && x.disqualifiedByRate),t (bad && x.byExcessPrice),t structureTest,t structureTest,t structureTest,
   t has,taxLine has "Apply regulatory allocations for insurance companies and other special classes.",
   t (!d.preferred && bad)]
end CorporateDistribution

def commonDividends (extra : Nat) : CorporateDistribution :=
  {facts:=ReplacementLaw.ordinaryFacts (ReplacementLaw.commonExample extra)}

theorem boundary_of_dividend_reduction :
    (commonDividends 0).result=some (935000,0) ∧ (commonDividends 1).result=some (1000001,0) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
