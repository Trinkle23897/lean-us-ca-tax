import TaxLaw.IndividualEstimateLaw
import TaxLaw.ReceiptsOfNonresidents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open MembersLaw (Retired StockIncome)

def carriageRows (x : Situs.Gross) : List EstimateLine :=
  let exempt := fun k : Situs.Protection => baseLine (x.nonresident && x.protection == k) 0
  [[clause x.nonresident (x.protection != .notProtected) (.signedDollars x.fromCalifornia)],
   baseLine (x.nonresident && x.protection != .notProtected) 0, exempt .seaman11108,
   exempt .rail11502, exempt .motor14503, exempt .air40116, exempt .military571]

def pensionPatternInfo : Situs.Plan → Bool × Bool × Option Situs.Benefits
  | .partner7701a2 r w p e b => (r,r && w && p && e,some b)
  | .nonqualified3121v2c b => (false,true,some b)
  | _ => (false,false,none)

def retirementSourcingRows (x : Retired) : List EstimateLine :=
  let q := x.plan
  let id := pensionPatternInfo q
  let b := id.2.2.getD ⟨false,false,false,0,false,false⟩
  let periodic := id.2.1 && b.equalIgnoringPermittedAdjustments && b.atLeastAnnual
  let excluded := (MembersLaw.awayIncome x).any (·.1)
  let category := fun p : Situs.Plan => taxLine (q == p) "Qualified retirement income."
  [baseLine excluded x.amountOtherwiseSourced ++
    missingEstimate (!x.day.valid) "Verify the receipt date." ++
    [clause (x.day.valid && x.nonresidentUponReceipt) excluded (.instruction "No §17952.5 exclusion.")],
   taxLine (Situs.qualified q) "Income qualifies by kind of plan.",
   category .exempt401a,category .simplified408k,category .annuity403a,category .contract403b,
   category .individual7701a37,category .eligible457,category .governmental414d,category .trust501c18,
   taxUnless id.2.1 (!Situs.pattern b) "Arrangement meets the plan and payment tests.",
   taxLine (periodic && (b.lifeOrJointLifeOrExpectancies || b.periodYears ≥ 10))
     "Qualifying series of substantially equal payments.",
   taxLine (periodic && b.lifeOrJointLifeOrExpectancies) "Life or life expectancy method.",
   taxLine (periodic && b.periodYears ≥ 10) "At least ten years.",
   taxLine (id.2.1 && b.afterRelevantEmploymentEnds && b.solelyExcessOverListedPlanLimits)
     "Excess benefit after termination.",
   taxLine id.2.1 "Ignore permitted predetermined total limits and cost of living adjustments.",
   category .uniformed1401, taxLine id.1 "Partner retired under the agreement.",
   taxLine (x.day.valid && x.day.stamp ≥ 19960101 && x.section114Effective) "Federal protection in effect.",
   taxLine true "Apply the federal reference dates in §17024.5(a)(1) except as provided."]

def ratioLine (q : Option Situs.Ratios) (assetSide : Bool) : EstimateLine :=
  let numerator := fun r => if assetSide then Situs.eligibleCost r else r.interestDividendsAndQualifyingGains
  let denominator := fun r : Situs.Ratios => if assetSide then r.allAssetCost else r.grossIncome
  let ok := q.any (fun r => Situs.consistent r && 10*numerator r ≥ 9*denominator r)
  [clause ok False (.rate ((q.map numerator).getD 0) ((q.map denominator).getD 1))]

def securitySourcingRows (x : StockIncome) : List EstimateLine :=
  let i := x.security
  let partner := match i.owner with | .partner r => some r | _ => none
  let fiduciary := match i.owner with | .beneficiary r _ => some r | _ => none
  let instrument := match i.asset with | .listed k | .optionOn k => some k | _ => none
  let asOption := match i.asset with | .optionOn _ => true | _ => false
  let partnershipAsset := match i.asset with | .partnershipInterest r => some r | _ => none
  let ok := Situs.valid i
  let holder := ok && Situs.passes i.receipt i.owner
  let source := (MembersLaw.investmentSitus x).map (·.2.2)
  let direct := match i.owner with | .direct _ => true | _ => false
  let isUnit := i.owner == .unitHolder851
  let security := fun k => taxLine (instrument == some k) "Listed kind of security."
  [[clause (x.nonresidentWhenEarned && ok && Situs.eligible i) (Situs.business i) (.dollars 0)] ++
    [clause (x.nonresidentWhenEarned && ok) (Situs.excluded i) (.signedDollars (source.getD 0))] ++
    missingEstimate (!ok) "Reconcile the qualifying investment and gross income fractions.",
   taxLine (direct && holder) "Only contacts through a broker, dealer or investment adviser.",
   taxLine (partner.isSome && holder) "Share through an investment partnership.",
   taxLine (fiduciary.isSome && holder) "Eligible account managed by a California corporate fiduciary.",
   taxLine (isUnit && holder) "RIC dividend.",
   taxLine (x.nonresidentWhenEarned && Situs.business i) "Separate related business or its working capital displaces the exclusion.",
   taxLine true "Apply the security and entity definitions.",
   taxLine (ok && partner.any Situs.investmentEntity) "Investment partnership.",
   ratioLine partner true, ratioLine partner false,
   taxLine (ok && fiduciary.any Situs.investmentEntity) "Qualifying trust or estate.",
   ratioLine fiduciary true, ratioLine fiduciary false,
   taxLine (ok && Situs.qualifying i.asset) "Qualifying security.",
   security .stockOrConvertible, security .bondOrDebt, security .currencyOrConvertibleForeign,
   security .agencySecuredMortgageOrAssetBacked, security .repoOrLoanParticipation, security .currencyContract,
   security .indexOrSimilarSecurityOrFuture,
   taxLine asOption "Sale or purchase option on a listed security.",
   taxLine (i.asset == .regulatedFuture) "Regulated futures contract.",
   taxUnless (ok && partnershipAsset.isSome) (partnershipAsset.any Situs.investmentEntity)
     "Exclude the partnership interest from qualifying securities."]

theorem security_and_working_capital :
    MembersLaw.investmentSitus (MembersLaw.portfolio 45000 false) = some (true,true,0) ∧
    MembersLaw.investmentSitus (MembersLaw.portfolio 44999 false) = some (true,false,20000) ∧
    MembersLaw.investmentSitus (MembersLaw.portfolio 45000 true) = some (true,false,20000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
