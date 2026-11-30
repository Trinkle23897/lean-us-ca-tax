import TaxLaw.ParachutePresentValue

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

structure SignificantAmendment where
  made : Date
  remainingPayWithoutAmendment : Nat
  deriving Repr, FromJson, ToJson
structure ChangeContract where
  -- Use the enforceable pre-change contract where applicable.
  -- Account for renewals under Q/A-47 and report post-change
  -- replacement value up to the old right separately (Q/A-23).
  made : Date
  preChange : Bool
  amendment : Option SignificantAmendment := none
  presumptionRebuttedByClearEvidence : Bool := false
  requiresActualChange : Bool := false
  conditionedOnCloselyAssociatedEvent : Option Date := none
  materialConnectionProvedOrDisproved : Option Bool := none
  deriving Repr, FromJson, ToJson
def recentAgreement (onDay event : Date) :=
  onDay.stamp ≤ event.stamp && (ISO.afterMonths onDay 12).stamp ≥ event.stamp
def materiallyConnected (day : Date) (x : ChangeContract) :=
  x.requiresActualChange || x.conditionedOnCloselyAssociatedEvent.any (fun t =>
    x.materialConnectionProvedOrDisproved.getD (recentAgreement t day || recentAgreement day t))
def presumedAward (day : Date) (x : ChangeContract) (n : Nat) :=
  if !x.preChange || x.presumptionRebuttedByClearEvidence then 0
  else if recentAgreement x.made day then n
  else match x.amendment with
    | none => 0
    | some a => if recentAgreement a.made day then n-a.remainingPayWithoutAmendment else 0
def validChangeContract (day : Date) (x : ChangeContract) :=
  x.made.valid && x.conditionedOnCloselyAssociatedEvent.all Date.valid &&
  (if x.preChange then x.made.stamp ≤ day.stamp else day.stamp ≤ x.made.stamp) &&
  x.amendment.all (fun a => x.preChange && a.made.valid && x.made.stamp ≤ a.made.stamp && a.made.stamp ≤ day.stamp)

structure AgreementViolation where
  generallyEnforcedLawAndMaterialPrejudice : Bool
  nontechnicalAndConnectedWithActualOrPotentialChange : Bool
  adjudicatedAdmittedOrOtherwiseProvedBySecretary : Bool
  deriving Repr, FromJson, ToJson
def violationEstablished (a : AgreementViolation) :=
  a.generallyEnforcedLawAndMaterialPrejudice && a.nontechnicalAndConnectedWithActualOrPotentialChange &&
    a.adjudicatedAdmittedOrOtherwiseProvedBySecretary
inductive ChangePaymentForm where
  | cash | severance | vestedProperty | vestedOption | otherCompensation | noncompensatory
  deriving DecidableEq, Repr, FromJson, ToJson
inductive ChangeAcceleration where
  | none
  -- Actual accelerated payment. For vesting contingent only
  -- on continued services, also supply the old vesting day.
  | faster (due : Date) (netThen : Nat) (serviceVest : Option Date) (absentTerms : DiscountBasis)
  -- Change-date vesting only. Cash is paid on the original date.
  | serviceOnly (scheduledVest : Date)
  deriving Repr, FromJson, ToJson
structure ChangeAward where
  id : Nat
  received : Date
  amountOrVestedFairValue : Nat
  form : ChangePaymentForm := .cash
  considerationPaid : Nat := 0
  contract : ChangeContract
  asWages3401 : Bool := false
  plan : ParachutePlanAccount := .none
  violation : Option AgreementViolation := none
  impairsPreferredRights : Bool := false
  vote : Option ParachuteApproval := none
  subjectToApproval : Nat := 0
  eligiblePastServicesProved : Nat := 0
  eligibleFutureServicesProved : Nat := 0
  acceleration : ChangeAcceleration := .none
  terms : DiscountBasis := {}
  expectedPaymentBP : Nat := 10000
  -- Q/A-11(c). Mutually consistent, timely withholding;
  -- readily ascertainable cash payments only, at the event.
  prepayExciseOnChange : Bool := false
  deriving Repr, FromJson, ToJson
def cashOnChange (x : ChangeAward) := x.form == .cash || x.form == .severance
def grossAward (x : ChangeAward) := x.amountOrVestedFairValue-x.considerationPaid
def approvedAward (c : Change280G) (f : ChangedFirm) (x : ChangeAward) :=
  if x.vote.any (validVoteExempts c.day f x.impairsPreferredRights) then x.subjectToApproval else 0
def validAward (c : Change280G) (x : ChangeAward) : Bool :=
  x.received.valid && validChangeContract c.day x.contract &&
  (x.contract.made.stamp ≤ x.received.stamp) &&
  x.expectedPaymentBP ≤ 10000 && x.subjectToApproval ≤ grossAward x && x.vote.all validApproval280G &&
  x.eligiblePastServicesProved+x.eligibleFutureServicesProved ≤ grossAward x &&
  (!x.prepayExciseOnChange || (realizedChange c && cashOnChange x && x.expectedPaymentBP == 10000 &&
     x.received.year > c.day.year)) &&
  match x.acceleration with
  | .none => true
  | .faster d _ oldVest _ => d.valid && x.received.stamp < d.stamp &&
      oldVest.all (fun v => v.valid && x.received.stamp < v.stamp && v.stamp ≤ d.stamp)
  | .serviceOnly v => v.valid && c.day.stamp < v.stamp && v.stamp ≤ x.received.stamp
def dueWithoutAcceleration (x : ChangeAward) :=
  match x.acceleration with | .faster old .. => old | _ => x.received
def determinesVesting (x : ChangeAward) :=
  match x.acceleration with | .none => false | _ => true
def commencement280G (x : ChangeContract) :=
  x.made.stamp > 19840614 || x.amendment.any (fun a => a.made.stamp > 19840614)
def excessSubjectToTest (c : Change280G) (f : ChangedFirm) (p : PayeeStatus) (x : ChangeAward) :=
  disqualified280G p && x.form != .noncompensatory && x.plan == .none &&
  !small280G c.day f.memberBefore && !f.exemptBeforeAndAfterUnderQ5 &&
    commencement280G x.contract && x.expectedPaymentBP ≥ 5000
def accelerationShare (n : Nat) (absentPV : Rat) (months : Nat) : Rat :=
  min (n:Rat) (max 0 (n-absentPV) + (n:Rat)*months/100)
theorem only_full_months_and_earned_service :
    effectiveFullMonths ⟨2009,1,15⟩ ⟨2011,1,15⟩ = 23 ∧
    accelerationShare 500000 406838 23 = 208162 ∧
    accelerationShare 500000 406838 120 = 500000 := by decide +kernel

-- Partial presumptions on accelerated payments need a separate
-- valuation of the old right. Require separately identified awards.
structure ContingentValue where
  nominal : Rat
  present : Rat
  futureExcluded : Nat
  eligiblePast : Nat
  deriving DecidableEq, Repr
def contingentValue (day : Date) (x : ChangeAward) (remaining presumed : Nat) (pv : Rat)
    (basedOnChange : Bool) : Option ContingentValue := do
  let amount := if basedOnChange then remaining else presumed
  if !basedOnChange || !determinesVesting x || presumed == remaining then
    let future := if x.form == .severance then 0 else min x.eligibleFutureServicesProved amount
    let net := amount-future
    let past := if x.form == .severance then 0 else min x.eligiblePastServicesProved net
    return ⟨net,net*pv,future,past⟩
  guard (presumed == 0)
  match x.acceleration with
  | .none => none
  | .faster later net oldVest basis =>
    let absentPV ← discount280G basis x.received later later
    let extra := (oldVest.map (effectiveFullMonths x.received)).getD 0
    let n := accelerationShare remaining (net*absentPV) extra
    return ⟨n,n*pv,0,0⟩
  | .serviceOnly scheduled =>
    let n := (remaining:Rat)*pv*(min 100 (effectiveFullMonths day scheduled):Nat)/100
    return ⟨n,n,0,0⟩
end TaxLaw.CorporateEarningsLaw
