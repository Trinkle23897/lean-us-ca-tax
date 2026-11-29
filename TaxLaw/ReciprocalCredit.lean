import TaxLaw.HearingPaths
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
abbrev days := California.Statute.plusDays
inductive PastDue where
  | judgmentOrPostHearing (judicialReviewEnded : Bool)
  | uncollectedAssessment (redeterminationEnded delinquentAtMostTenYears : Bool)
  | neither
  deriving Repr,ToJson,FromJson
def qualifyingDebt : PastDue → Bool
  | .judgmentOrPostHearing yes => yes
  | .uncollectedAssessment over young => over && young
  | .neither => false
structure Certified where
  debt : PastDue
  caAddressOnThatFederalReturn : Bool
  proposedByCertifiedMailReturnReceipt : Bool
  daysToPresentEvidence : Nat
  evidenceConsideredAndEnforceabilityFound : Bool
  otherConditionsIncludingAmountAndEffortsMetAndSecretaryNotified : Bool
  deriving Repr,ToJson,FromJson
def qualifies (x : Certified) :=
  qualifyingDebt x.debt && x.caAddressOnThatFederalReturn && x.proposedByCertifiedMailReturnReceipt &&
    x.daysToPresentEvidence≥60 && x.evidenceConsideredAndEnforceabilityFound &&
    x.otherConditionsIncludingAmountAndEffortsMetAndSecretaryNotified
structure Owing where
  usTaxBeingCredited : Nat
  properlyCertifiedPastSupport : Nat
  notifiedOtherFederalDebt : Nat
  oldCAIncomeTax : Nat
  caFirstExercisesCredit : Bool
  certificationOfRemainder : Certified
  electedNextUS : Nat
  electedNextCA : Nat
  deriving Repr,ToJson,FromJson
structure Split where
  stateCreditOld : Nat
  stateNextYear : Nat
  stateCash : Nat
  usIncomeTaxCreditOld : Nat
  support : Nat
  agency : Nat
  topToCalifornia : Nat
  usNextYear : Nat
  usCash : Nat
  oldStateTaxRemaining : Nat
  deriving DecidableEq,Repr,ToJson
def stateFirst (u c : Nat) (x : Owing) : Split :=
  let s := if x.caFirstExercisesCredit then min c x.oldCAIncomeTax else 0
  let n := min (c-s) x.electedNextCA
  let tax := min u x.usTaxBeingCredited
  let support := min (u-tax) x.properlyCertifiedPastSupport
  let f := min (u-tax-support) x.notifiedOtherFederalDebt
  let a := u-tax-support-f
  let due := x.oldCAIncomeTax-s
  let toCA := if qualifies x.certificationOfRemainder then min a due else 0
  let next := min (a-toCA) x.electedNextUS
  ⟨s,n,c-s-n,tax,support,f,toCA,next,a-toCA-next,due-toCA⟩
theorem no_double_offset (u c : Nat) (x : Owing) :
   let r := stateFirst u c x
   r.stateCreditOld + r.topToCalifornia + r.oldStateTaxRemaining = x.oldCAIncomeTax := by
  dsimp [stateFirst]; split <;> split <;> omega
theorem allocated (u c : Nat) (x : Owing) :
   let r := stateFirst u c x
   r.stateCreditOld+r.stateNextYear+r.stateCash=c ∧
     r.usIncomeTaxCreditOld+r.support+r.agency+r.topToCalifornia+r.usNextYear+r.usCash=u := by
  dsimp [stateFirst]; split <;> split <;> omega
theorem opportunity (u c : Nat) (x : Owing) (h : x.certificationOfRemainder.daysToPresentEvidence<60) :
   (stateFirst u c x).topToCalifornia=0 := by
  simp [stateFirst,qualifies,show ¬ x.certificationOfRemainder.daysToPresentEvidence≥60 by omega]
def offsets : Article "US:6402" :=
  ⟨onFacts (fun a : Nat × Nat × Owing => stateFirst a.1 a.2.1 a.2.2)⟩
inductive Recipient where
  | taxpayer | bothAsPaid | corporateSuccessor | shareholdersOnDissolution
def creditState : Article "CA:19301" :=
  ⟨onFacts (fun q : Recipient × Nat × Nat =>
     let (toWhom,excess,thenDueChosenForCreditBothIfJoint) := q
     (min excess thenDueChosenForCreditBothIfJoint,toWhom,excess-thenDueChosenForCreditBothIfJoint))⟩
def notRequired : Article "CA:19302" :=
  ⟨onFacts (fun q : Nat × Nat =>
     let (foundNotDue,electedCollectionOnPayable) := q
     ("Record. May refund to payor or representative.",foundNotDue-electedCollectionOnPayable))⟩
def agreement : Article "CA:19377.5" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_irsOrQualifyingOtherStateAndDebt,_netDisplacement) => "FTB may contract. Discretionary litigation referral in FTB name.")⟩
def resourceExclusion : Article "US:6409" :=
  ⟨direct (fun q : Bool × Date => q.1)
    (fun (_coveredIndividualRefundAndAssistanceProgram,received) => ("Exclude as income. Resource exclusion ends",months received 12))⟩
def installments : Article "US:6403" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (extraInstallment,unpaidInstallments,paidTotal,correctTax) := q
    (min extraInstallment unpaidInstallments,paidTotal-correctTax))⟩
end TaxLaw.ReleaseRefund
