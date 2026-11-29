import TaxLaw.AnnualNotice
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
def settlementReport (binding : Date) (knownOrExpectedAmount : Nat) :=
  binding.year≥2022 && knownOrExpectedAmount≥50000
def governments : Article "US:6050X" :=
  ⟨direct (fun q : Bool × Date × Nat => q.1) (fun (_coveredCase,d,amount) => settlementReport d amount)⟩
def lifeSales : Article "US:6050Y" := ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
  let (acquiredReportableSale,issuerReceivedNoticeA2,issuerNotifiedForeignTransfer,paidReportableDeath) := q
  (acquiredReportableSale,issuerReceivedNoticeA2 || issuerNotifiedForeignTransfer,paidReportableDeath))⟩
def qualifyingPremium (distribution : Date) (issued : Bool) :=
  issued && distribution.stamp>20251229
def policyCopy : Article "US:6050Z" :=
  ⟨direct (fun q : Date × Bool × Nat => qualifyingPremium q.1 q.2.1)
    (fun (_distribution,_certifiedIssuerProvidesRequiredPremiumStatement,statementYear) => january statementYear)⟩
theorem two_days : qualifyingPremium ⟨2025,12,29⟩ true = false ∧
    qualifyingPremium ⟨2025,12,30⟩ true = true ∧ qualifyingPremium ⟨2025,12,31⟩ true = true := by decide
def planRegistration : Article "US:6057" := ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
  let (planSubjectToVesting,separatedThisYear,entitledDeferredVestedAtYearEnd,paidRetirement) := q
  planSubjectToVesting && separatedThisYear && entitledDeferredVestedAtYearEnd && !paidRetirement)⟩
def merger : Article "US:6058" :=
  ⟨direct (fun q : Bool × Date × Date => q.1)
    (fun (_coveredMergerConsolidationOrTransfer,filed,event) => decide (civilDay filed + 30 ≤ civilDay event))⟩
def actuarial : Article "US:6059" := ⟨onFacts (fun q : Bool × Nat × Bool =>
  let (definedBenefit412,indexFromFirstPlanYear,moreFrequentWhenOrdered) := q
  definedBenefit412 && (indexFromFirstPlanYear%3==0 || moreFrequentWhenOrdered))⟩
structure CoveredNotices where
  year : Nat
  providerOfEssential : Bool
  subjectLargeEmployer : Bool
  conspicuousNoticeSatisfiesTimingAccessAndManner : Bool
  requested : Option Date
  otherwiseRegularDeadline : Date
  deriving Repr,ToJson,FromJson
def noticeOwed (n : CoveredNotices) : Option Date :=
  if n.conspicuousNoticeSatisfiesTimingAccessAndManner then n.requested.map (fun d =>
     Remedy.laterDate (january n.year) (California.Statute.plusDays 30 d))
  else some n.otherwiseRegularDeadline
def coverageProvider : Article "US:6055" := ⟨direct CoveredNotices.providerOfEssential noticeOwed⟩
def largeEmployers : Article "US:6056" := ⟨direct CoveredNotices.subjectLargeEmployer noticeOwed⟩
theorem automatic_notice (n : CoveredNotices) (missing : !n.conspicuousNoticeSatisfiesTimingAccessAndManner) :
    noticeOwed n = some n.otherwiseRegularDeadline := by simp at missing; simp [noticeOwed,missing]
end TaxLaw.ReturnsData
