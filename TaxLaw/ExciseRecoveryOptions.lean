import TaxLaw.ExciseClaimIntervals
import TaxLaw.Refunds

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive ErrorKind where
  | refund | credit
  deriving DecidableEq, Repr, ToJson, FromJson

structure ErrorClaim where
  kind : ErrorKind
  grossCents : Nat
  properlyPaidOrCreditedCents : Nat
  warrantDate : Option Date
  creditDate : Option Date
  proposedDeficiencyDate : Date
  articleStartsAt : String
  fraud : Bool
  deriving Repr, ToJson, FromJson

def erroneousCents (x : ErrorClaim) := x.grossCents-x.properlyPaidOrCreditedCents
def recoveryStart (x : ErrorClaim) :=
  if x.kind == .refund then x.warrantDate else x.creditDate
def recoveryDates (x : ErrorClaim) :=
  x.proposedDeficiencyDate.valid && (recoveryStart x).any
    (fun t => t.valid && t.stamp ≤ x.proposedDeficiencyDate.stamp)
def deficiencyOption (refs : List String) (x : ErrorClaim) :=
  erroneousCents x > 0 && recoveryDates x && refs.contains x.articleStartsAt &&
    (x.fraud || (recoveryStart x).any fun d => Procedure.withinMonths d 36 x.proposedDeficiencyDate)

theorem fraud_cannot_change_authority (refs : List String) (x : ErrorClaim)
    (bad : ¬refs.contains x.articleStartsAt) :
    deficiencyOption refs {x with fraud := true} = false := by
  have absent : refs.contains x.articleStartsAt = false := by
    cases e : refs.contains x.articleStartsAt
    · rfl
    · exact (bad e).elim
  simp only [deficiencyOption,absent,Bool.and_false,Bool.false_and]

def mistakenCredit (ref : String) (day : Nat) : ErrorClaim :=
  ⟨.credit,125000,80000,some ⟨2023,1,1⟩,some ⟨2022,5,20⟩,⟨2025,5,day⟩,ref,false⟩
theorem credit_clock_uses_credit_date :
    let x := mistakenCredit "30173" 21
    erroneousCents x = 45000 ∧
    deficiencyOption ["30173"] (mistakenCredit "30173" 20) ∧
    deficiencyOption ["30173"] x = false ∧
    deficiencyOption ["30173"] {x with fraud := true} := by decide +kernel

def erroneousRows (src plaintiff : String) (refs : List String) (x : ErrorClaim) : Plan Effect :=
  let error := erroneousCents x > 0
  let known := recoveryDates x
  let day := (recoveryStart x).getD x.proposedDeficiencyDate
  ⟨src,[
   [clause error False (.instruction (plaintiff ++
      " may sue in the people's name in a competent Sacramento County court.")),
    clause error False (.cents (erroneousCents x))],
   [clause error False (.instruction (if plaintiff == "The department"
       then "Alternatively, the department may recover the erroneous portion."
       else "Alternatively, the board may recover the erroneous portion.")),
    clause (error ∧ known) x.fraud (.deadline (Procedure.months day 36)),
    clause (deficiencyOption refs x) False (.instruction
      ("May issue a discretionary deficiency determination under the article beginning at §" ++
       x.articleStartsAt ++ ".")),
    clause (error ∧ ¬known) False (.review "Supply the applicable warrant or credit and determination dates.")]]⟩

structure RecoveryAction where
  actionUnder : String
  subdivisionA : Bool
  attorneyGeneralConsents : Bool
  deriving Repr, ToJson, FromJson

def venueRows (src ref : String) (a : RecoveryAction) : Plan Effect :=
  sentence src (clause (a.actionUnder = ref ∧ a.subdivisionA) (¬a.attorneyGeneralConsents)
    (.instruction "The court may order a change in place of trial."))

def prosecutionRows (src ref : String) (a : RecoveryAction) : Plan Effect :=
  ⟨src,[[
    clause (a.actionUnder = ref ∧ a.subdivisionA) (src = ref)
      (.instruction "Attorney General must prosecute. Apply civil procedure on summons service, pleadings, proof, trials and appeals."),
    clause (src = ref) False (.review "The printed subdivision (a) reference points to this unsubdivided section.")]]⟩

theorem consent_is_necessary (src ref : String) (a : RecoveryAction)
    (h : a.actionUnder = ref) (sub : a.subdivisionA) (absent : ¬a.attorneyGeneralConsents) :
    decidePlan (venueRows src ref a) = [[.excepted]] := by
  simp [venueRows,sentence,clause,decidePlan,judge,h,sub,absent]

structure ErrorInterest where
  refundRecoveryUnder : String
  actionDate : Date
  amountInErrorCents : Nat
  agencyHasDeterminedCause : Bool
  filedRefundClaim : Bool
  otherCauseByPayer : Bool
  otherCauseByRelatedParty : Bool
  repaymentNoticeServed : Option Date
  interestDate : Date
  deriving Repr, ToJson, FromJson

def neitherCaused (x : ErrorInterest) :=
  x.agencyHasDeterminedCause && !x.otherCauseByPayer && !x.otherCauseByRelatedParty
def graceEnd (x : ErrorInterest) := x.repaymentNoticeServed.map (California.Statute.plusDays 30)
def graceOperativeDate (ref : String) := if ref == "6961" then 19990701 else 20000101
def graceApplicable (ref : String) (x : ErrorInterest) :=
  x.refundRecoveryUnder == ref && x.actionDate.valid && x.actionDate.stamp ≥ graceOperativeDate ref &&
    x.amountInErrorCents > 0 && neitherCaused x && x.repaymentNoticeServed.all (·.valid)
def interestBar (ref : String) (x : ErrorInterest) :=
  graceApplicable ref x && x.interestDate.valid &&
    (graceEnd x).all (fun d => x.interestDate.stamp < d.stamp)
def graceRows (src ref : String) (x : ErrorInterest) : Plan Effect :=
  let pending := !x.actionDate.valid || !x.interestDate.valid ||
    !x.repaymentNoticeServed.all (·.valid) || !x.agencyHasDeterminedCause
  ⟨src,[
    [clause (interestBar ref x) False (.instruction "No interest on the erroneous refund for this date."),
     clause (graceApplicable ref x ∧ (graceEnd x).isSome) False
       (.deadline ((graceEnd x).getD x.actionDate)),
     clause (x.refundRecoveryUnder = ref ∧ pending) False
       (.review "Verify service, dates and the finding of causation.")],
    [clause (x.refundRecoveryUnder = ref ∧ x.actionDate.valid) (x.actionDate.stamp < graceOperativeDate ref)
       (.instruction "Recovery action on or after the operative date.")]]⟩

theorem filing_is_not_causation (ref : String) (x : ErrorInterest) :
    interestBar ref {x with filedRefundClaim := true} = interestBar ref x := rfl
def erroneousRefund (ref : String) : ErrorInterest :=
  ⟨ref,⟨2025,5,21⟩,45000,true,true,false,false,some ⟨2025,6,1⟩,⟨2025,6,30⟩⟩
set_option maxRecDepth 40000 in
theorem notice_starts_grace :
    let x := erroneousRefund "30381"
    interestBar "30381" x ∧
    interestBar "30381" {x with interestDate := ⟨2025,7,1⟩} = false ∧
    interestBar "30381" {x with interestDate := ⟨2025,7,1⟩, repaymentNoticeServed := none} := by
  decide +kernel

end TaxLaw.StateProcedureLaw
