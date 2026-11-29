import TaxLaw.PipeROW
namespace TaxLaw.CountyMarket
open SourceReading Procedure Merchants Lean
structure Sale where
 daysAfter : Int
 closePlaceAndTime : Bool
 characteristicsAndCashEquivalentComparable : Bool
 enforceableRestriction : Bool
 similarRestriction : Bool
 negligibleEffectProven : Bool
 permanenceRebutted : Bool
 remainingLifeAndMaterialEffect : Bool
 equivalentNaturalLimitsOnComparable : Bool
 deriving Repr,ToJson,FromJson
def restrictionTest (x : Sale) :=
 !x.enforceableRestriction || x.similarRestriction || x.negligibleEffectProven ||
 (x.permanenceRebutted && (!x.remainingLifeAndMaterialEffect || x.equivalentNaturalLimitsOnComparable))
-- Sufficient comparison route for restricted parcels, without excluding
-- other kinds of evidence that are separately admitted by law.
def supports (x : Sale) :=
 x.daysAfter ≤ 90 && x.closePlaceAndTime && x.characteristicsAndCashEquivalentComparable && restrictionTest x
theorem upper_days (x : Sale) (late : x.daysAfter > 90) : supports x = false := by
 simp [supports,show ¬x.daysAfter≤90 by omega]
theorem enforceable_unrebutted (x : Sale) (h : x.enforceableRestriction)
 (r : !x.permanenceRebutted) (s : !x.similarRestriction)
 (n : !x.negligibleEffectProven) : supports x = false := by
 simp at r s n
 simp [supports,restrictionTest,r,s,n,h]
def presumedAircraft (year : Nat) (classesSitusAndOriginalLimitsEstablished rebutted : Bool)
 (cost comparative : List Nat) :=
 if year≥2005 && year≤2016 && classesSitusAndOriginalLimitsEstablished && !rebutted then
   some (min cost.sum comparative.sum)
 else none
theorem expired_jet_presumption (a b : List Nat) (ok rebut : Bool) :
 presumedAircraft 2025 ok rebut a b = none := rfl
structure Rent where
 subsidized236Or515 : Bool
 lowIncomeCreditsAllocatedTCAC : Bool
 grossInclBenefits : Nat
 federalInterestPaidToLender : Nat
 benefitCreditFederalAndState : Nat
 disjointIncomeComponentsMethodConfirmed : Bool
 alternativeSale : Sale
 deriving Repr,ToJson,FromJson
def subsidy (x : Rent) := if x.subsidized236Or515 then x.federalInterestPaidToLender else 0
def credits (x : Rent) := if x.lowIncomeCreditsAllocatedTCAC then x.benefitCreditFederalAndState else 0
def countable (x : Rent) := x.grossInclBenefits-subsidy x-credits x
theorem income_balance (x : Rent) (h : subsidy x+credits x≤x.grossInclBenefits) :
 countable x+subsidy x+credits x=x.grossInclBenefits := by unfold countable; omega
structure EvidenceUse where
 usableComparable : Bool
 annualRevenue : Nat
 interestExcluded : Nat
 creditExcluded : Nat
 deriving Repr,DecidableEq,ToJson
def costEvidence (x : Rent) : Except String EvidenceUse :=
 if x.disjointIncomeComponentsMethodConfirmed && x.federalInterestPaidToLender+x.benefitCreditFederalAndState≤x.grossInclBenefits
 then .ok ⟨supports x.alternativeSale,countable x,subsidy x,credits x⟩
 else .error "需核定住房融资、所得估价方式、TCAC 抵免及无重复收入"
def units (days : Nat) (rebutted : Bool) : Rent :=
 ⟨true,true,220000,32000,48000,true,⟨days,true,true,true,false,false,rebutted,true,true⟩⟩
def residentialSite : Article "CA:401.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat =>
    let (principalOnLien,oneFamilySite,residentialOnly,agAllowsSingle,ordinary,homesite) := q
    if principalOnLien && oneFamilySite && (residentialOnly || agAllowsSingle) then min ordinary homesite else ordinary)⟩
def boardData : Article "CA:401.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (costData,commercialIndustrial,heardReviewedApproved,suppliedOtherNecessary,locallyAdapted) := q
    (costData || (commercialIndustrial && heardReviewedApproved)) && suppliedOtherNecessary && locallyAdapted)⟩
def specialUseProfit : Article "CA:401.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (limitedMarketSpecial,costBased,marketProof,notFullyOffset) := q
    if limitedMarketSpecial && costBased then some (marketProof && notFullyOffset) else none)⟩
def firstAviation : Article "CA:401.15" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Nat × Option Nat =>
    let (fy,certificated,offers50963Credit,timelyEligibleEscape,enrolled,escapeAmount) := q
    if fy≤1997 && certificated && offers50963Credit then (if timelyEligibleEscape then escapeAmount else some enrolled) else none)⟩
def percentGood : Article "CA:401.16" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (tangibleCostApproach,separateFactors,firstConditionReported,averages,minimumUnsupported) := q
    !tangibleCostApproach || (!(separateFactors && firstConditionReported && averages) && !minimumUnsupported))⟩
def jets : Article "CA:401.17" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × List Nat × List Nat =>
    let (year,appropriate,rebutted,one,two) := q
    presumedAircraft year appropriate rebutted one two)⟩
def industryFactor : Article "CA:401.20" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date × Date × Bool =>
    let (properBoardFactors,coveredIndustry,lastReviewed,sixYearsBeforeLien,lien,rebutted) := q
    coveredIndustry && properBoardFactors && lastReviewed.stamp≥sixYearsBeforeLien.stamp && lastReviewed.stamp≤lien.stamp && !rebutted)⟩
def cultivation : Article "CA:402" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (sameQuality,situatedAlike,a,b) := q
    !(sameQuality && situatedAlike) || a==b)⟩
def limitations : Article "CA:402.1" :=
  ⟨direct Sale.enforceableRestriction (fun x => (!x.permanenceRebutted,restrictionTest x))⟩
def mustRecord : Article "CA:402.2" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (agency,affordableOwnerOccupied) := q
    agency && affordableOwnerOccupied)⟩
def healthLimits : Article "CA:402.3" :=
  ⟨onFacts (fun q : Bool × String =>
    let (statutoryCovenant,code) := q
    statutoryCovenant && ["25202.5","25222.1","79055","25230"].contains code)⟩
def nearby : Article "CA:402.5" :=
  ⟨onFacts supports⟩
def lender : Article "CA:402.9" :=
  ⟨onFacts subsidy⟩
def housingCredit : Article "CA:402.95" :=
  ⟨onFacts credits⟩
def landPatent : Article "CA:403" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (boughtState,patented,value,principalDue) := q
    if boughtState && !patented then value-principalDue else value)⟩
def location : Article "CA:404" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (taxable,stateAssessed,taxingAgencyAtSite) := q
    if taxable && !stateAssessed then some taxingAgencyAtSite else none)⟩
def rollParties : Article "CA:405" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (taxableLocal,onLienOrEnsuingSecured,jointUnsecured,noticesToBoth) := q
    (taxableLocal && (onLienOrEnsuingSecured || jointUnsecured),!jointUnsecured || noticesToBoth))⟩
def periodic : Article "CA:405.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (underXIIIA,restrictedByLaw) := q
    if underXIIIA then none else some restrictedByLaw)⟩
def statistics : Article "CA:407" :=
  ⟨onFacts (fun julyFirstMonday : Nat => if julyFirstMonday≥1 && julyFirstMonday≤7 then some (julyFirstMonday+7) else none)⟩
end TaxLaw.CountyMarket
