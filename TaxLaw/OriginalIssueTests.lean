import TaxLaw.IssuerContinuity

namespace TaxLaw.IncomeDeductionsLaw
open Lean StockExclusionLaw

/-- The issuance group and operating summaries use values after
    look-through. Extra valuation rows must reconcile when supplied. -/
structure BusinessReview where
  history : OneShareHistory
  afterByEntity : Option (List (List Property))
  subsidiaryTest : Option (Markets.Fraction × Markets.Fraction)
  specialActivities : List SpecialUse
  deemedRedemptionsIncluded : Bool
  deriving Repr, ToJson, FromJson

def issueCorroborated (x : BusinessReview) :=
  x.afterByEntity.all (fun p => valuation p == some x.history.original.groupImmediatelyAfter) &&
  x.subsidiaryTest.all (fun p => (voting p).isSome)

def examinedShare (x : BusinessReview) :=
  if issueCorroborated x then exclusionLedger x.history else none

def noExclusionDetail : ExclusionLedger := ⟨false,false,false,0,0,0,0,false,0,0,0,0,0,0,0⟩

/-- §1202(a) and (b), including both printed (b)(4) paragraphs.
    P.L. 119-21 §70431(c)(2) appends an asset-indexing paragraph
    to (b), although the amounts occur in (d). For subsequent
    issuance years the indexing reference requires resolution. -/
def capRows (x : BusinessReview) : List EstimateLine :=
  let q := x.history
  let result := examinedShare x
  let valid := result.isSome
  let details := result.getD noExclusionDetail
  let gain := valid && details.eligibleGain > 0
  let direct := baseLine gain
  let first := q.firstHolding.stamp
  let cut := 20250704
  let young := newYears true (coverageInterval q)
  let old := gain && !young
  let latest := gain && young
  let zone := old && details.zoneAmount > 0
  let band75 := old && 20090217 < first && first ≤ 20100927
  let band100 := old && 20100927 < first
  let separate := q.filing == .mfs
  let indexed := latest && q.yearStart.year > 2026
  let sell := Assets.indexedLimit q.yearStart.stamp 15000000 (q.yearIncrease15m.getD 0)
  let buys := q.original.issued.year > 2026
  [baseLine valid details.excluded ++ missingEstimate (!valid)
      "Resolve the issuer, periods, ownership history, one-lot basis and all outside conditions.",
   numbers (old && first ≤ 20090217) 50,
   numbers latest details.ordinaryPercentage,
   numbers zone 60 ++ baseLine zone details.zoneAmount,
   taxLine zone "Apply transition rules analogous to former §1400B(b)(5) and (7).",
   quarterDate zone ⟨2018,12,31⟩,
   taxUnless (old && q.original.empowermentZoneGain) q.dcEnterprise "Outside the DC Enterprise Zone.",
   quarterDate band75 q.firstHolding,
   numbers band75 75,
   taxUnless (valid && q.original.empowermentZoneGain) band75 "Check the zone rate separately.",
   quarterDate band75 q.firstHolding,
   quarterDate band100 q.firstHolding,
   numbers band100 100,
   taxUnless (valid && q.original.empowermentZoneGain) band100 "Check the zone rate separately.",
   quarterDate band100 q.firstHolding,
   numbers (valid && young) details.ordinaryPercentage,
   taxLine valid "Determine acquisition after §1223 and the applicable date.",
   quarterDate true ⟨2025,7,4⟩,
   quarterDate (valid && q.yearStart.stamp > cut) q.firstHolding,
   direct details.taken,
   direct details.annualDollarLimit, direct details.aggregateBasisLimit, direct (basisForLimit q),
   baseLine valid details.eligibleGain,
   taxLine (gain && separate) "Apply separate-return dollar limits.",
   baseLine (old && separate) 5000000,
   baseLine (latest && separate) (sell/2),
   installmentLine (gain && q.filing == .mfj) (50*details.taken),
   taxLine gain "Determine marital status under §7703.",
   direct details.annualDollarLimit,
   baseLine old details.annualDollarLimit,
   baseLine latest details.annualDollarLimit,
   baseLine latest q.original.priorUsed,
   baseLine latest 0,
   baseLine indexed sell,
   baseLine indexed 15000000,
   numbers indexed 2025,
   baseLine indexed (sell-15000000),
   taxLine (valid && young && (details.beginsNewPermanentZero || q.earlierNewThresholdExceeded))
     "A prior excess permanently exhausts this issuer's later dollar limit.",
   missingEstimate buys "Printed asset-indexing reference requires resolution for post-2026 issues.",
   baseLine buys 75000000, numbers buys 2025, baseLine buys 10000]

def periodAmounts (s : QSBS.Stock) (includePeriod : QSBS.AssetPeriod → Bool) :=
  (s.periods.filter includePeriod).length

/-- §1202(c)–(e). Each period must be evaluated independently.
    Counts identify periods passing or failing a particular condition. -/
def stockRows (x : BusinessReview) : List EstimateLine :=
  let s := x.history.original
  let val := StockExclusionLaw.qualified true s
  let issuedOK := issued true s == some true
  let sized := sizeLimit true s.issued
  let hasFacts := issueCorroborated x && issueWindow s
  let business := !s.periods.isEmpty && s.periods.all amountsOK
  let bins := fun test => numbers business (periodAmounts s test)
  let industry := fun (className : QSBS.Business) => bins (fun p => p.active.any (fun r => r.1 == className && r.2 > 0))
  let special := fun (f : SpecialUse → Bool) => numbers (!x.specialActivities.isEmpty)
    (x.specialActivities.filter (fun a => f a && used a)).length
  let related := buybacks s true s.purchases
  let all := buybacks s false s.purchases
  let excess := QSBS.substantial all && 20*all.value>s.openingValueBeforeRedemptions
  let after := x.afterByEntity.getD []
  let controlled := x.subsidiaryTest.bind voting
  let c := hasFacts && s.atIssue == .domesticC
  [taxLine (hasFacts && val == some true) "Qualified before any transfer.",
   taxLine (c && s.issued.stamp > 19930810) "Domestic C corporation after August 10, 1993.",
   taxLine (hasFacts && issuedOK) "Issuer meets issue-date tests.",
   taxLine (hasFacts && directConsideration s) "Original issue directly or through an underwriter.",
   taxLine (s.acquisition == .money || s.acquisition == .nonStockProperty) "Money or property other than stock.",
   taxUnless (s.acquisition == .services || s.acquisition == .underwriting)
      (s.acquisition == .underwriting) "Services to the issuer.",
   taxLine (ready s) "Verified periods cover substantially all and meet the operating tests." ++
      missingEstimate (val.isNone) "Verify operating coverage and redemption history.",
   bins (fun a => a.specializedSBIC && a.type == .domesticC),
   taxLine (s.periods.any (·.specializedSBIC)) "Verify the specialized SBIC license for each claimed period.",
   taxUnless (coveredRedemptions s) (QSBS.substantial related) "No disqualifying related redemption.",
   taxUnless (coveredRedemptions s) excess "No significant general redemption.",
   numbers (hasFacts && x.deemedRedemptionsIncluded) s.purchases.length,
   baseLine hasFacts sized,
   taxLine c "Eligible domestic C corporation.",
   baseLine (hasFacts && s.groupMaximumBefore ≤ sized) s.groupMaximumBefore,
   baseLine (hasFacts && s.groupImmediatelyAfter ≤ sized) s.groupImmediatelyAfter,
   taxLine (hasFacts && s.reportingAgreement) "Issuer agrees to required reporting.",
   baseLine (hasFacts && x.afterByEntity.isSome) ((group after).toNat),
   taxLine (hasFacts && x.afterByEntity.isSome) "Substitute contribution-date FMV before subsequent adjustments.",
   numbers (hasFacts && x.afterByEntity.isSome) after.length,
   taxLine (hasFacts && controlled == some true) "Combine corporations in the established parent-subsidiary group.",
   taxLine (controlled == some true) "Ownership exceeds half in votes or value.",
   taxLine hasFacts "Disregard §1563(a)(4).",
   bins QSBS.active,
   bins (fun p => p.total>0 && 5*(2*QSBS.activeAmount p+QSBS.working p)≥8*p.total),
   bins (fun p => p.type == .domesticC),
   special (fun a => match a with | .preparatory .. => true | _ => false),
   special (fun a => match a with | .preparatory _ start _ _ _ _ => start | _ => false),
   special (fun a => match a with | .preparatory _ _ us abroad _ _ => us || abroad | _ => false),
   special (fun a => match a with | .preparatory _ _ _ _ inside _ => inside | _ => false),
   special (fun a => match a with | .preparatory _ _ _ _ _ n => n == 0 | _ => false),
   industry .other,
   industry .listedServices ++ industry .reputationOrSkill,
   industry .bankingOrSimilar, industry .farming, industry .depletableProducts, industry .hotelRestaurantOrSimilar,
   bins (fun p => p.type == .domesticC),
   bins (fun p => p.type == .discOrFormer),
   bins (fun p => p.type == .ric || p.type == .reit || p.type == .remic),
   bins (fun p => p.type == .cooperative),
   taxLine (controlled == some true) "Disregard subsidiary shares and debt. Look through ratably to assets and business.",
   bins (fun p => !p.specializedSBIC && 10*p.portfolioNonSubsidiaries > p.total-p.liabilities),
   taxLine (controlled == some true) "More than half the votes or value constitutes a subsidiary.",
   bins (fun p => QSBS.working p > 0),
   special (fun a => match a with | .investment capital _ => capital | _ => false),
   special (fun a => match a with | .investment _ soon => soon | _ => false),
   bins (fun p => p.atLeastTwoYearsOld && 2*p.workingCapital>p.total),
   bins (fun p => !p.specializedSBIC && 10*p.inactiveRealEstate>p.total),
   special (fun a => match a with | .rights _ => true | _ => false)]

end TaxLaw.IncomeDeductionsLaw
