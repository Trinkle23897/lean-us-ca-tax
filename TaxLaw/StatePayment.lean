import TaxLaw.PaymentChoices
import California.Administration
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
def initialDue : Article "CA:19001" :=
  ⟨direct (fun q : Bool × Date × String => !q.1) (fun q => q.2)⟩
def advance : Article "CA:19004" :=
  ⟨onFacts (fun proposedDue : Date × Date => decide (proposedDue.1.stamp < proposedDue.2.stamp))⟩
def payee : Article "CA:19005" := ⟨onFacts (fun electronic : Bool =>
   ("Franchise Tax Board",if electronic then "electronic" else "USD check as prescribed permitted"))⟩
def application : Article "CA:19007" :=
  ⟨onFacts (fun yearEstimates : Nat × List Nat => (yearEstimates.1,yearEstimates.2.sum))⟩
def consequences : Article "CA:19010" :=
  ⟨direct (fun collectionOverride : Bool => !collectionOverride) (fun _ => "Same collection and assessment for estimates")⟩
structure Collector where
  requiredFailedThenNotifiedByHandOrRegistered : Bool
  postNoticeTaxCollectedBeforeCancellation : Bool
  onDate : Date
  bankHolidays : List Date
def segregate : Article "CA:19009" :=
  ⟨direct (fun x : Collector => x.requiredFailedThenNotifiedByHandOrRegistered &&
     x.postNoticeTaxCollectedBeforeCancellation)
    (fun x => ("Segregate in state bank until paid under FTB trust",TraderRights.businessAfter x.onDate 2 x.bankHolidays))⟩
structure Dissolution where
  legalAllocationOfUnpaidJointTaxByYear : Bool
  servedOrAcknowledged : Bool
  grossReportable : Nat
  liabilityRelieved : Nat
  obtainedClearanceAndFiledInCourt : Bool
def revised (x : Dissolution) :=
  x.legalAllocationOfUnpaidJointTaxByYear && x.servedOrAcknowledged &&
    ((x.grossReportable ≤ 150000 && x.liabilityRelieved ≤ 7500) || x.obtainedClearanceAndFiledInCourt)
def court : Article "CA:19006" := ⟨onFacts revised⟩
theorem clearance (x : Dissolution) (high : x.liabilityRelieved > 7500)
    (noCert : !x.obtainedClearanceAndFiledInCourt) : revised x = false := by
  simp at noCert
  simp [revised,Nat.not_le.mpr high,noCert]
structure Electronic where
  priorRequiredOrAuthorizedAfterValidDiscontinuance : Bool
  waiverControlsCurrent : Option Bool
  currentPaymentDollars : Nat
  authorizedElectronicMethod : Bool
  reasonableNotWillful : Bool
  coveredTriggerPayment : Bool
  originalTaxAfterMathCheck : Nat
  deriving Repr,ToJson,FromJson
structure EFT where
  requiredForThisPayment : Bool
  requiredLaterSubjectToWaiver : Bool
  wrongMethodPenaltyCents : Nat
  deriving Repr,ToJson,DecidableEq
def wires (individual : Bool) (x : Electronic) : EFT :=
  let now := x.waiverControlsCurrent.getD x.priorRequiredOrAuthorizedAfterValidDiscontinuance
  let more := California.Admin.electronicRequired x.priorRequiredOrAuthorizedAfterValidDiscontinuance
    (if x.coveredTriggerPayment then x.currentPaymentDollars else 0) x.originalTaxAfterMathCheck
  let p := if now && !x.authorizedElectronicMethod && !x.reasonableNotWillful then
     (if individual then 1 else 10)*x.currentPaymentDollars else 0
  ⟨now,more,p⟩
def corporate : Article "CA:19011" := ⟨onFacts (wires false)⟩
def individualEFT : Article "CA:19011.5" := ⟨onFacts (wires true)⟩
theorem written_waiver (which : Bool) (x : Electronic) (released : x.waiverControlsCurrent = some false) :
    (wires which x).wrongMethodPenaltyCents = 0 := by simp [wires,released]
structure WirePair where
  asIndividual : EFT
  asCorporation : EFT
  deriving Repr,ToJson,DecidableEq
def wirePair (x : Electronic) : Except String WirePair := .ok ⟨wires true x,wires false x⟩
def wireOne (n : Nat) (had : Bool) : Electronic := ⟨had,none,n,false,false,true,72000⟩
end TaxLaw.Additions
