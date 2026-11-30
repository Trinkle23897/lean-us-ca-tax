import TaxLaw.FilingByExemptEntities
namespace TaxLaw.EntityIncomeLaw
open Lean

structure SuspendedPeriod where
    conductedActivities : Bool
    receivedIncomeGrantsGiftsOrOtherAssets : Bool
    informationFiledAnd23772AmountsPaid : Bool
    deriving Repr,ToJson,FromJson

def reportable (q : SuspendedPeriod) :=
    q.conductedActivities || q.receivedIncomeGrantsGiftsOrOtherAssets

inductive LossOfPowers where
   | exempt23775 | exempt23301or23301_5 | other
   deriving Repr,ToJson,FromJson,DecidableEq

structure Revivor where
    ground : LossOfPowers
    complied23305a : Bool
    appliedForRevivor : Bool
    ftbRequiresNewApplication : Bool
    appliedForExemption : Bool
    remediedCausalDeficiencies : Bool
    yearsAndPartialYears : List SuspendedPeriod
    deriving Repr,ToJson,FromJson

def conditionsOfRevivor (q : Revivor) :=
   q.complied23305a && q.appliedForRevivor &&
     (!q.ftbRequiresNewApplication || q.appliedForExemption) &&
     q.remediedCausalDeficiencies &&
     q.yearsAndPartialYears.all (fun p => !reportable p || p.informationFiledAnd23772AmountsPaid)

def remedies (q : Revivor) :=
   (q.ground == .exempt23775 && conditionsOfRevivor q,
    q.ground == .exempt23301or23301_5)

theorem all_active_periods (q : Revivor) (v : Bool × Bool) :
   some (remedies q)=some v ↔
   (v.1 ↔ q.ground = .exempt23775 ∧ q.complied23305a ∧ q.appliedForRevivor ∧
       (q.ftbRequiresNewApplication → q.appliedForExemption) ∧ q.remediedCausalDeficiencies ∧
       ∀ p∈q.yearsAndPartialYears, (p.conductedActivities ∨ p.receivedIncomeGrantsGiftsOrOtherAssets) →
          p.informationFiledAnd23772AmountsPaid) ∧
   (v.2 ↔ q.ground = .exempt23301or23301_5) := by
   have allYears : (q.yearsAndPartialYears.all (fun p => !reportable p ||
           p.informationFiledAnd23772AmountsPaid)) ↔
       ∀ p∈q.yearsAndPartialYears, (p.conductedActivities ∨ p.receivedIncomeGrantsGiftsOrOtherAssets) →
          p.informationFiledAnd23772AmountsPaid := by
         simp [List.all_eq_true,reportable];grind
   rcases v with ⟨a,b⟩;simp [remedies,conditionsOfRevivor];grind

inductive LostStatus where
  | attorneyGeneral | discretionaryNoncompliance | outsideActivity | other
  deriving Repr,ToJson,FromJson,DecidableEq

structure Reestablishment where
   lost : LostStatus
   newApplication : Bool
   filedAndPaidAllCausesOfRevocation : Bool
   provedActivityCorrected : Bool
   provedFutureOperationExempt : Bool
   provedGapTaxPaid : Bool
   deriving Repr,ToJson,FromJson

def ordinaryRelief (q : Reestablishment) :=
   q.lost != .other && q.newApplication && q.filedAndPaidAllCausesOfRevocation
def extraProof (q : Reestablishment) :=
   q.provedActivityCorrected && q.provedFutureOperationExempt && q.provedGapTaxPaid
def statusRemedy (q : Reestablishment) :=
   ordinaryRelief q && (q.lost != .outsideActivity || extraProof q)

theorem special_reestablishment (q : Reestablishment) (v : Bool) :
   some (statusRemedy q)=some v ↔
     (v ↔ q.newApplication ∧ q.filedAndPaidAllCausesOfRevocation ∧
        (q.lost = .attorneyGeneral ∨ q.lost = .discretionaryNoncompliance ∨
           (q.lost = .outsideActivity ∧ q.provedActivityCorrected ∧
             q.provedFutureOperationExempt ∧ q.provedGapTaxPaid))) := by
   cases h : q.lost <;> simp [statusRemedy,ordinaryRelief,extraProof,h] <;> grind

/-- Days from a common origin. Calendar dates and timely delivery
    are input facts. A required revocation and relief from a prior
    disallowance are distinct procedures. -/
structure AGAction where
   charitableCorporation12582_1RequiredToFile : Bool
   exemptAndMissedRequiredRegistrationOrPeriodicReport : Bool
   ftbReceivedWrittenAGNotice : Option Nat
   ftbMailedIntentToRevoke : Option Nat
   actEffective : Nat
   allPastAndCurrentDocumentsReceivedByAG : Bool
   ftbReceivedAGConfirmation : Option Nat
   previouslyDisallowedUnder2000Act : Bool
   restoration : Reestablishment
   asOfDay : Nat
   deriving Repr,ToJson,FromJson

def lastCureDay (q : AGAction) : Option Nat := do
   let a ← q.ftbReceivedWrittenAGNotice
   let f ← q.ftbMailedIntentToRevoke
   if !q.exemptAndMissedRequiredRegistrationOrPeriodicReport || f<a || f>q.asOfDay
     then none else some ((if a<q.actEffective then q.actEffective else f)+120)

def requiredRevocation (q : AGAction) : Option Nat := do
   let d ← lastCureDay q
   if q.asOfDay>d && !q.ftbReceivedAGConfirmation.any (·≤d) then some (d+1) else none

structure AGDecision where
   agMustPromptlyNotifyBoardAndCorporation : Bool
   lastDay : Option Nat
   revokeEffectiveDay : Option Nat
   earlierDisallowanceTreatedAsRevocation : Bool
   mayReestablishPriorStatus : Bool
   deriving Repr,ToJson,DecidableEq

def agDecision (q : AGAction) : Option AGDecision :=
    if !q.charitableCorporation12582_1RequiredToFile then none else
       some ⟨q.allPastAndCurrentDocumentsReceivedByAG,lastCureDay q,requiredRevocation q,
             q.previouslyDisallowedUnder2000Act,q.previouslyDisallowedUnder2000Act &&
               q.ftbReceivedAGConfirmation.any (·≤q.asOfDay) &&
               statusRemedy {q.restoration with lost := .attorneyGeneral}⟩

theorem revoke_after_120_days (q : AGAction) (n : Nat) :
   requiredRevocation q=some n ↔ ∃ a f, q.ftbReceivedWrittenAGNotice=some a ∧
       q.ftbMailedIntentToRevoke=some f ∧ q.exemptAndMissedRequiredRegistrationOrPeriodicReport ∧
       a≤f ∧ f≤q.asOfDay ∧ n=(if a<q.actEffective then q.actEffective else f)+121 ∧
       n≤q.asOfDay ∧ (∀ t,q.ftbReceivedAGConfirmation=some t → n≤t) := by
   unfold requiredRevocation lastCureDay
   cases q.ftbReceivedWrittenAGNotice <;> cases q.ftbMailedIntentToRevoke <;>
      cases q.ftbReceivedAGConfirmation <;> simp <;> grind

theorem decision_and_prior_law (q : AGAction) (v : AGDecision) :
   agDecision q=some v ↔ q.charitableCorporation12582_1RequiredToFile ∧
      v.agMustPromptlyNotifyBoardAndCorporation=q.allPastAndCurrentDocumentsReceivedByAG ∧
      v.lastDay=lastCureDay q ∧ v.revokeEffectiveDay=requiredRevocation q ∧
      v.earlierDisallowanceTreatedAsRevocation=q.previouslyDisallowedUnder2000Act ∧
      (v.mayReestablishPriorStatus ↔ q.previouslyDisallowedUnder2000Act ∧
          q.restoration.newApplication ∧ q.restoration.filedAndPaidAllCausesOfRevocation ∧
          ∃ day, q.ftbReceivedAGConfirmation=some day ∧ day≤q.asOfDay) := by
    cases v;cases h : q.ftbReceivedAGConfirmation <;>
      simp [agDecision,h,statusRemedy,ordinaryRelief] <;> grind

def agClock (confirmation : Nat) : AGAction :=
   ⟨true,true,some 8,some 11,1,true,some confirmation,false,
     ⟨.attorneyGeneral,false,false,false,false,false⟩,145⟩
end TaxLaw.EntityIncomeLaw
