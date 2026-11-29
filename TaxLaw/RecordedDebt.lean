import TaxLaw.CollectionNotice
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
structure Judgment where
  qualifyingUnpaid : Nat
  properCertificateFiled : Bool
  copyRecordedInCounty : Option Date
  renewalInCounty : Option Date
  earlierReleaseOrDischarge : Option Date
  ftbRequest : Bool
def enter (x : Judgment) := x.qualifyingUnpaid>0 && x.properCertificateFiled
def closes (fromDate : Date) (early : Option Date) :=
  let last := months fromDate 120
  if let some stop := early then (if stop.stamp<last.stamp then stop else last) else last
def renewed (x : Judgment) : Option (Date × Date) := do
  let d ← x.copyRecordedInCounty
  let r ← x.renewalInCounty
  if r.stamp<d.stamp || r.stamp≥(closes d x.earlierReleaseOrDischarge).stamp then none
  else some (r, closes r x.earlierReleaseOrDischarge)
def fileCourt : Article "CA:19201" :=
  ⟨direct (fun x : Judgment => x.qualifyingUnpaid>0)
     (fun x => ("May file certificate requesting judgment with county clerk",x.qualifyingUnpaid))⟩
def immediateJudgment : Article "CA:19202" := ⟨direct enter Judgment.qualifyingUnpaid⟩
def recordedCourt : Article "CA:19203" :=
  ⟨direct enter (fun x => x.copyRecordedInCounty.map (fun d => (d,closes d x.earlierReleaseOrDischarge)))⟩
def rerecording : Article "CA:19204" := ⟨direct enter renewed⟩
def executeIt : Article "CA:19205" := ⟨direct enter Judgment.ftbRequest⟩
def releaseOrSubordinate : Article "CA:19206" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_otherLienSufficient,_collectionNotJeopardized) => "May release all or part or subordinate.")⟩
def ineffective : Article "CA:19207" :=
  ⟨direct (fun includingInterestUnenforceable : Bool => includingInterestUnenforceable) (fun _ => "May release.")⟩
def conclusive : Article "CA:19208" :=
  ⟨onFacts (fun ftbCertificateReleaseOrSubordination : Bool => ftbCertificateReleaseOrSubordination)⟩
def recordingCost : Article "CA:19209" :=
  ⟨direct (fun q : Bool × Nat => q.1) (fun (_recordedReleaseUnder19206or7,cost) => cost)⟩
def preference : Article "CA:19253" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (insolvent,assignment,estateInsufficient,processAgainstAbsentEstate,priorLienOrSecurity,servicePriority) := q
    (insolvent || assignment || estateInsufficient || processAgainstAbsentEstate) &&
       !priorLienOrSecurity && !servicePriority)⟩
structure RecoveryFee where
  exempt23701 : Bool
  delinquentAfterMailedWarning : Bool
  noRequiredReturnFirst25DaysAfterMailedDemand : Bool
  adjustedCollectionAndFilingFeesForClassAndDate : Option (Nat × Nat)
def fees (x : RecoveryFee) : Option Nat :=
  if x.exempt23701 || (!x.delinquentAfterMailedWarning && !x.noRequiredReturnFirst25DaysAfterMailedDemand) then some 0
  else x.adjustedCollectionAndFilingFeesForClassAndDate.map (fun (c,f) =>
     (if x.delinquentAfterMailedWarning then c else 0)+(if x.noRequiredReturnFirst25DaysAfterMailedDemand then f else 0))
def collectCosts : Article "CA:19254" := ⟨onFacts (fun x => (fees x, "No interest on these fees."))⟩
theorem no_old_fee (x : RecoveryFee) (u : x.adjustedCollectionAndFilingFeesForClassAndDate = none)
    (h : !x.exempt23701) (d : x.delinquentAfterMailedWarning) : fees x = none := by
  simp at h; simp [fees,h,d,u]
def roundCreditOrDemand : Article "CA:19256" :=
  ⟨onFacts (fun amountInCents : Nat => (amountInCents+50)/100)⟩
structure PersonalAuction where
  collectibleTaxAssessedOwnerProperty : Bool
  allowedMailAllAndContentsDays : Nat
  newspaperAvailable : Bool
  newspaperDays : Nat
  locationsPostedForTenDays : Nat
  paidInFullBySaleTime : Bool
def notices (x : PersonalAuction) :=
  x.collectibleTaxAssessedOwnerProperty && !x.paidInFullBySaleTime &&
    x.allowedMailAllAndContentsDays≥10 &&
    (if x.newspaperAvailable then decide (x.newspaperDays≥10) else decide (x.locationsPostedForTenDays≥3))
def statePersonal : Article "CA:19262" := ⟨onFacts notices⟩
inductive Dest where
  | holdForCourt | taxpayerWithReceipt | treasurerInTrust
  deriving DecidableEq,Repr,ToJson
def surplusAfter (proceeds dues : Nat) (priorInterestNotice receipt : Bool) : Nat × Option Dest :=
  (proceeds-dues, if proceeds≤dues then none else
    if priorInterestNotice then some .holdForCourt else if receipt then some .taxpayerWithReceipt else some .treasurerInTrust)
def excessSale : Article "CA:19263" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool =>
     ("Bill of sale vests title",surplusAfter q.1 q.2.1 q.2.2.1 q.2.2.2))⟩
theorem protect_prior_claim (c d : Nat) (h : d<c) (receipt : Bool) :
   (surplusAfter c d true receipt).2 = some .holdForCourt := by simp [surplusAfter,Nat.not_le.mpr h]
def electronicOrder : Article "CA:19264" :=
  ⟨onFacts (fun employerConsents : Bool => (employerConsents,"May receive employer return electronically."))⟩
def assistance8161 : Article "CA:19265.5" :=
  ⟨direct (fun q : Date × Bool => q.1.year<2027 && q.2)
      (fun (_when,_qualifyingPaymentAndLiability) => "Protect from withholding and levy.")⟩
def recordsPenalty (notFurnishedYear : Nat) (willful reasonableCauseAccepted : Bool) :=
  if willful && !reasonableCauseAccepted then min 100000 (50*notFurnishedYear) else 0
def financialMatch : Article "CA:19266" :=
  ⟨onFacts (fun q : Nat × Bool × Bool => recordsPenalty q.1 q.2.1 q.2.2)⟩
end TaxLaw.DueProcess
