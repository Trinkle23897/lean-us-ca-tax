import TaxLaw.AdviserFiles
import TaxLaw.AdvisedFunds
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
def eachFund : Article "US:6032" :=
  ⟨direct (fun bankMaintainsCommonTrust : Bool => bankMaintainsCommonTrust)
    (fun _ => "Annual itemized and participant return.")⟩
def yearsWithout (consecutiveRequiredMissed : Nat) (thirdDue : Date) :=
  (consecutiveRequiredMissed≥2,if consecutiveRequiredMissed≥3 then some thirdDue else none)
def lostExempt : Article "US:6033" :=
  ⟨onFacts (fun q : Nat × Date => yearsWithout q.1 q.2)⟩
structure FundDuty where
  splitInterest4947a2 : Bool
  charity4947a1 : Bool
  charityClaim642c : Bool
  requiresCurrentDistributionOfAllNet : Bool
  requiresCurrentDistributionOfAllTaxable : Bool
  deriving Repr,ToJson,FromJson
def fundedUS (a : FundDuty) :=
  a.splitInterest4947a2 || (a.charityClaim642c && !a.charity4947a1 && !a.requiresCurrentDistributionOfAllNet)
def fundedCA (a : FundDuty) := a.charityClaim642c && !a.requiresCurrentDistributionOfAllTaxable
theorem split_still_files (x : FundDuty) (h : x.splitInterest4947a2) : fundedUS x := by simp [fundedUS,h]
def twoKinds : Article "US:6034" := ⟨onFacts fundedUS⟩
def charityClaimCA : Article "CA:18635" := ⟨onFacts fundedCA⟩
def beneficiaryBy (requiredHere distribution allocation : Bool) (due : Date) :=
  if requiredHere && (distribution || allocation) then some due else none
def ownerTrust : Article "US:6034A" :=
  ⟨onFacts (fun x : Bool × Bool × Bool × Date => beneficiaryBy x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
def ownerTrustCA : Article "CA:18635.5" := ⟨ownerTrust.rule⟩
theorem without_distribution (d : Date) : beneficiaryBy true false true d = some d := rfl
def fiduciaryOfficer : Article "US:6036" :=
  ⟨direct (fun x : Bool × Bool => x.1 && !x.2)
     (fun (_specifiedReceiverTrusteeAssigneeExecutor,_regulatoryRelief) => "Notice of qualification to Secretary.")⟩
def referenceFiduciary : Article "US:6040" :=
  ⟨direct (fun fiduciaryCapacity : Bool => fiduciaryCapacity) (fun _ => ["6212","6901(g)","6903"])⟩
structure Solicitor where
  currentRecent5YearsOrSuccessorOrganization : Bool
  deductible170c : Bool
  normalReceiptsAfterAggregation : Nat
  letterOrCall : Bool
  coordinatedNumberDuringYear : Nat
def nonCharity (s : Solicitor) :=
  s.currentRecent5YearsOrSuccessorOrganization && !s.deductible170c &&
    s.normalReceiptsAfterAggregation > 100000 && (!s.letterOrCall || s.coordinatedNumberDuringYear>10)
def warning : Article "US:6113" :=
  ⟨direct nonCharity (fun _ => "Conspicuous recognizable statement of nondeductibility as federal charitable contribution.")⟩
def exchangeCA : Article "CA:18648.5" :=
  ⟨direct (fun x : Charity.Exchange × Bool => Charity.noticeDue x.1)
    (fun (_payment,federalComplianceShown) => !federalComplianceShown)⟩
structure Inspect where
  qualifyingOrganizationAnnualReturn : Bool
  firstApplicableDay : Date
  requestedInPersonOrInWritingAt : Date
  byMail : Bool
  widelyAvailableOrExemptHarassment : Bool
def withinPublicPeriod (q : Inspect) :=
  let t := q.requestedInPersonOrInWritingAt.stamp
  q.qualifyingOrganizationAnnualReturn && q.firstApplicableDay.stamp≤t && t<(months q.firstApplicableDay 36).stamp
def publicInspection : Article "US:6104" :=
  ⟨direct withinPublicPeriod (fun q =>
     (true, if q.widelyAvailableOrExemptHarassment then none else
       some (California.Statute.plusDays (if q.byMail then 30 else 0) q.requestedInPersonOrInWritingAt)))⟩
end TaxLaw.ReturnsData
