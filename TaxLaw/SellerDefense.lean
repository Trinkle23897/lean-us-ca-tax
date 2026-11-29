import TaxLaw.MerchantInterest
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
structure Spouse where
  forUnderstatementFinalDeterminationOrForDefaultReturnDue : Date
  firstContact : Option Date
  filed : Date
  resJudicata : Bool
  coveredUnderstatementOrReportedUnpaid : Bool
  attributableToOtherUnder6456be : Bool
  knewOrPrudentPersonWould : Bool
  inequitableConsideringBenefitAndAllFacts : Bool
  taxAndAdditionsAttributable : Nat
def spouseLast (q : Spouse) := later (months q.forUnderstatementFinalDeterminationOrForDefaultReturnDue 60)
  (q.firstContact.map (months · 12))
def innocent : Article "CA:6456" :=
  ⟨direct (fun q : Spouse => !q.resJudicata && q.filed.stamp ≤ (spouseLast q).stamp &&
      q.inequitableConsideringBenefitAndAllFacts)
    (fun q => (if q.coveredUnderstatementOrReportedUnpaid && q.attributableToOtherUnder6456be &&
                 !q.knewOrPrudentPersonWould then "shall relieve" else "may relieve under procedures",
               q.taxAndAdditionsAttributable))⟩
structure Advice where
  requester : String
  claimant : String
  particularQuestionAndFullDescriptionInWriting : Bool
  boardWroteBackTaxabilityOrConditions : Bool
  reasonablyReliedFailureToFileOrPayTimely : Bool
  chargedOrCollectedTaxOrPaidUse : Bool
  rescindedOrModifiedByNoticeAt : Option Nat
  legalChangeOrFinalDecisionInvalidatingAt : Option Nat
  transactionAt : Nat
  bothCopiesSwornFactsAndInformation : Bool
def personal (q : Advice) :=
  q.claimant == q.requester && q.particularQuestionAndFullDescriptionInWriting &&
    q.boardWroteBackTaxabilityOrConditions && q.reasonablyReliedFailureToFileOrPayTimely &&
    !q.chargedOrCollectedTaxOrPaidUse &&
    ![q.rescindedOrModifiedByNoticeAt,q.legalChangeOrFinalDecisionInvalidatingAt].any
      (fun x => x.any (· ≤ q.transactionAt))
def writing : Article "CA:6596" :=
  ⟨direct personal (fun q => ("Board finding permits relief of 6051 and 6201 taxes and additions",
    !q.bothCopiesSwornFactsAndInformation))⟩
inductive WhyLate where
  | none
  | deathOrSeriousIllnessOfPersonOrKinCaused
  | emergency8558Caused
  | catastropheDirectlyAffectedOperationsCaused
  | wrongAddressAgencyCaused
  | onceInShorterOfThreeYearsAndBusinessLife
  | voluntaryPriorCorrectionAndPaymentBeforeAgencyContact
  | otherReasonableCauseOrBeyondControl
  deriving ToJson, FromJson, Repr, DecidableEq
structure Retained where
  assessedArts2to4 : Bool
  determination : Date
  knowinglyCollectedIncludingHeldOutAbsorbed : Bool
  periodMonths : Nat
  collectedTaxLiabilityCents : Nat
  notTimelyRemittedCents : Nat
  cause : WhyLate
  ordinaryCare : Bool
  willfulNeglect : Bool
  deriving ToJson, FromJson, Repr
def small (q : Retained) := q.notTimelyRemittedCents ≤ 150000*q.periodMonths ||
  4*q.notTimelyRemittedCents ≤ q.collectedTaxLiabilityCents
def failureExcused (q : Retained) := q.cause != .none && q.ordinaryCare && !q.willfulNeglect
def keepRule : Rule Retained Nat :=
  ⟨fun q => q.determination.year ≥ 2025 && q.assessedArts2to4 && q.knowinglyCollectedIncludingHeldOutAbsorbed,
   fun q => small q || failureExcused q,fun q => nearest q.notTimelyRemittedCents 40, fun _ => 0⟩
def withheld : Article "CA:6597" := ⟨asRule keepRule⟩
structure Held where
  appliesBeforeExceptions : Bool
  smallAmount : Bool
  mustRelieveForCause : Bool
  remainingFortyCents : Nat
  deriving ToJson, Repr, DecidableEq
def fine (q : Retained) : Except String Held := do
  if !q.determination.valid2025 || q.periodMonths == 0 ||
      q.notTimelyRemittedCents > q.collectedTaxLiabilityCents then
    throw "Check period length, collected tax base and date of determination."
  let active := keepRule.trigger q
  return ⟨active,small q,active && !small q && failureExcused q,
    if active then branch keepRule q else 0⟩
def kept (amount : Nat) (first : Bool) : Retained :=
  ⟨true,⟨2025,2,1⟩,true,3,2400000,amount,
    if first then .onceInShorterOfThreeYearsAndBusinessLife else .none,true,false⟩
theorem relief_or_either_small (q : Retained) :
    (q.notTimelyRemittedCents ≤ 150000*q.periodMonths ∨
    4*q.notTimelyRemittedCents ≤ q.collectedTaxLiabilityCents ∨ failureExcused q) →
    branch keepRule q = 0 := by
  simp only [branch,keepRule,small]; grind
end TaxLaw.Merchants
