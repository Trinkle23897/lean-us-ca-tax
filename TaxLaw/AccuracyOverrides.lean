import TaxLaw.AccuracyPair
namespace TaxLaw.Sanctions
open SourceReading Procedure Merchants Lean
/-- All findings concern a single distinct item. Overlapping regimes
    must be resolved before imposing an accuracy penalty. -/
structure ListedMatter where
  filedByTaxpayer : Bool
  listed : Bool
  reportableSignificantTaxPurpose : Bool
  causedIncomeIncreaseIncludingDeemed : Nat
  causedDecreaseInCredits : Nat
  jurisdictionHighestRateBps : Nat
  coveredByFraudOr6662hOrI : Bool
  noneconomicPenalty19774 : Bool
  disclosedUnder6011OrEquivalent : Bool
  reasonableAndGoodFaith : Bool
  authority : Bool
  validMoreLikelyBelief : Bool
  lacksSubstance : Bool
def measure (x : ListedMatter) :=
  x.causedIncomeIncreaseIncludingDeemed*x.jurisdictionHighestRateBps+10000*x.causedDecreaseInCredits
def reportRate (us : Bool) (x : ListedMatter) :=
  if !x.filedByTaxpayer || !(x.listed || x.reportableSignificantTaxPurpose) ||
    x.coveredByFraudOr6662hOrI || (!us && x.noneconomicPenalty19774) then 0
  else if !x.disclosedUnder6011OrEquivalent then 30
  else if x.authority && x.validMoreLikelyBelief && x.reasonableAndGoodFaith && !x.lacksSubstance then 0
  else 20
def reportAmount (us : Bool) (x : ListedMatter) := (reportRate us x * measure x+5000)/10000
def reportUS : Article "US:6662A" := ⟨onFacts (reportAmount true)⟩
def reportCA : Article "CA:19164.5" := ⟨onFacts (reportAmount false)⟩
def noneconomic : Article "CA:19774" :=
  ⟨direct (fun x : ListedMatter × Bool => x.1.noneconomicPenalty19774) (fun (x,disclosedOnReturn) =>
    (measure x*(if disclosedOnReturn then 20 else 40)+5000)/10000)⟩
theorem no_duplicate (x : ListedMatter) (a : x.noneconomicPenalty19774) :
    reportAmount false x = 0 := by simp [reportAmount,reportRate,a]
theorem no_fraud_overlap (us : Bool) (x : ListedMatter) (a : x.coveredByFraudOr6662hOrI) :
    reportAmount us x = 0 := by simp [reportAmount,reportRate,a]
structure Exceptional where
  correctPart11Tax : Nat
  statutoryReportedIncluding338 : Nat
  laterLaw : Nat
  imposedApportionment25137 : Nat
  eligibleFederalMethodChange : Nat
  reasonableRelianceChiefCounselAdvice : Nat
  verified2025NonoverlappingCombinedBase : Bool
  deriving Repr,ToJson,FromJson
def gap (x : Exceptional) := x.correctPart11Tax-x.statutoryReportedIncluding338
def large (x : Exceptional) := gap x > 1000000 && 5*gap x > x.statutoryReportedIncluding338
def freeAmount (x : Exceptional) := x.laterLaw+x.imposedApportionment25137+x.eligibleFederalMethodChange+
   x.reasonableRelianceChiefCounselAdvice
def additional (x : Exceptional) := if large x then 20*(gap x-freeAmount x) else 0
def big : Article "CA:19138" := ⟨direct Exceptional.verified2025NonoverlappingCombinedBase additional⟩
theorem more_than_both (x : Exceptional) :
    additional x > 0 ↔ gap x > 1000000 ∧ 5*gap x > x.statutoryReportedIncluding338 ∧ gap x > freeAmount x := by
  simp only [additional,large,Bool.and_eq_true,decide_eq_true_eq]; split <;> omega
structure Separate where
  understatement : Nat
  largeHere : Bool
  exceptedDollars : Nat
  additionalPenaltyCents : Nat
  deriving Repr,ToJson,DecidableEq
def companyGap (x : Exceptional) : Except String Separate := do
  if !x.verified2025NonoverlappingCombinedBase || freeAmount x > gap x then
    throw "Need adjusted timely shown tax, combined aggregate and established disjoint exceptions, open 2025 §19138."
  return ⟨gap x,large x,freeAmount x,additional x⟩
def difference (over thresholdLaw : Nat) : Exceptional :=
  ⟨12000000+over,10000000,thresholdLaw,0,0,0,true⟩
end TaxLaw.Sanctions
