import California.Year

/-! Repeated procedural clauses. Tests concern only the named condition.
    Facts must include any required findings by the appropriate agency.
    Dates are civil ordinals or elapsed calendar periods after extensions. -/
namespace California.Statute
open Lean

inductive Procedure where
  | writing | emergencyWindow | exemptRequest | publicAfter | publicBefore | awardBefore
  | reliance | amendment | financialDisability | activeAgent | businessDay | lateSettlement
  | overpayment | managedInterest | response | recording | claimRequired | noAction
  | finality | hearing | waiver | negligence | fraud
  deriving DecidableEq, Repr, ToJson

inductive Facts where
  | form (written specificGrounds : Bool)
  | emergency (monthsElapsed : Nat) (emergencyContinues : Bool)
  | extension (agencyExtended inDesignatedArea : Bool)
  | publicRecord (amountCents daysOpenBefore daysOpenAfter : Nat)
  | rely (requester recipient : String)
  | amend (proposed decision : Nat)
  | disability (supportedUnableToManage expectedDeath : Bool)
      (durationMonths : Nat) (authorizedAgent : Bool)
  | agent (authorized : Bool)
  | dayType (weekend stateHoliday : Bool)
  | settlement (nextBankingDay actualDay : Nat)
  | overpayment (agencyFoundIntentOrCarelessness : Bool)
  | managed (completed verified covered : Bool) (usualRatePPM : Nat)
  | dayOrdinal (trigger : Nat)
  | recording (priorNotice entitledToCopy : Bool)
  | claim (dulyFiled : Bool)
  | waiting (sixMonthsExpired noticeMailed : Bool)
  | petition (elapsedDays : Nat) (requestedOral : Bool)
  | timely (metDeadline : Bool)
  | deficiency (amountCents : Nat) (negligenceOrDisregard fraudOrEvasion : Bool)
  deriving FromJson, ToJson, Repr

inductive Answer where
  | condition (met : Bool)
  | member (included : Bool)
  | irc (adopted : Bool)
  | day (ordinal : Nat)
  | nominalDeadline (date : Date)
  | rate (numerator denominator : Nat)
  | penaltyCents (amount : Nat)
  | interestBarred
  | waived
  | exemptFromRequest
  | reconsider (oralRequired : Bool) (minNoticeDays : Nat)
  deriving DecidableEq, Repr, ToJson

/-- 'none' includes missing facts, wrong question, or no conclusion under
    a one-way rule. In particular, absence of a bar never awards interest.
    Disability additionally requires proof and no authorized financial agent. -/
def Procedure.evaluate : Procedure → Facts → Option Answer
  | .writing, .form w g => some (.condition (w && g))
  | .emergencyWindow, .emergency m active => some (.condition (m < 12 && active))
  | .exemptRequest, .extension issued covered =>
    if issued && covered then some .exemptFromRequest else none
  | .publicAfter, .publicRecord amt _ after =>
    if amt > 5000000 then some (.condition (after ≥ 10)) else none
  | .publicBefore, .publicRecord amt before _ =>
    if amt > 5000000 then some (.condition (before ≥ 10)) else none
  | .awardBefore, .publicRecord _ before _ => some (.condition (before ≥ 10))
  | .reliance, .rely requester recipient =>
    if requester == "" || recipient == "" then none else some (.condition (requester == recipient))
  | .amendment, .amend proposed decision => some (.condition (proposed < decision))
  | .financialDisability, .disability proof fatal months authorized =>
    some (.condition (proof && (fatal || months ≥ 12) && !authorized))
  | .activeAgent, .agent active => if active then some (.member false) else none
  | .businessDay, .dayType weekend holiday => some (.member (!weekend && !holiday))
  | .lateSettlement, .settlement next settled =>
    if settled > next then some (.day settled) else none
  | .overpayment, .overpayment found => if found then some .interestBarred else none
  | .managedInterest, .managed done verified covered rate =>
    if done && verified && covered then some (.rate rate 2000000) else none
  | .response, .dayOrdinal received => some (.day (received+30))
  | .recording, .recording notice copy => some (.condition (notice && copy))
  | .claimRequired, .claim filed => some (.condition filed)
  | .noAction, .waiting expired mailed => some (.condition (expired && !mailed))
  | .finality, .dayOrdinal served => some (.day (served+30))
  | .hearing, .petition n requested =>
    if n ≤ 30 then some (.reconsider requested (if requested then 10 else 0)) else none
  | .waiver, .timely met => if !met then some .waived else none
  | .negligence, .deficiency n true _ => some (.penaltyCents (ppm n 100000))
  | .fraud, .deficiency n _ true => some (.penaltyCents (ppm n 250000))
  | _, _ => none

theorem disclosure_direction :
    Procedure.publicAfter.evaluate (.publicRecord 5000001 10 0) = some (.condition false) ∧
    Procedure.publicBefore.evaluate (.publicRecord 5000001 10 0) = some (.condition true) ∧
    Procedure.publicAfter.evaluate (.publicRecord 5000000 0 0) = none := by decide +kernel

theorem penalty_units (n : Nat) :
    Procedure.fraud.evaluate (.deficiency (4*n) false true) = some (.penaltyCents n) := by
  simp only [Procedure.evaluate, ppm, Option.some.injEq, Answer.penaltyCents.injEq]
  omega

end California.Statute
