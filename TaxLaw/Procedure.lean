import TaxLaw.SourceReading

/-! Several California tax and fee statutes repeat the same procedure.
    Keep the decision reusable but require the PARTICULAR source
    anchor, including its version, in the case submitted to a draft.
    Agency, taxpayer, article and amount always refer to that part.
    A duty or permission here does not assert its exercise. -/
namespace TaxLaw.Procedure
open SourceReading Evidence Lean California

structure Rule (α β : Type) where
  trigger : α → Bool
  exception : α → Bool
  ordinary : α → β
  special : α → β

variable {α β : Type}

def whenTrue (a : α → Bool) (y : α → β) : Rule α β :=
  ⟨a, fun _ => false, y, y⟩

def all (y : α → β) := whenTrue (fun _ => true) y
def overridden (e : α → Bool) (y z : α → β) : Rule α β :=
  ⟨fun _ => true,e,y,z⟩

def branch (r : Rule α β) (x : α) :=
  if r.exception x then r.special x else r.ordinary x

def guarded (v : Anchor) (r : Rule α β) : LocalReading.Reading :=
  checked (fun x : Anchor × α => x.1 == v && r.trigger x.2)
    (fun x => r.exception x.2) (fun x => r.ordinary x.2) (fun x => r.special x.2)
    (fun x => branch r x.2) (fun _ _ => rfl)

def decideFor (v : Anchor) (r : Rule α β) (s : Subject (Anchor × α)) : Decision β :=
  (guarded v r).run s

theorem only_this_version (v : Anchor) (r : Rule α β) (s : Subject (Anchor × α)) :
    (decideFor v r s = .effect (branch r s.facts.2) ↔
      s.governing = some true ∧ s.facts.1 = v ∧ r.trigger s.facts.2 = true) ∧
    (s.governing = none → decideFor v r s = .review) := by
  change (applyWhen s _ _ = _ ↔ _) ∧ (_ → applyWhen s _ _ = _)
  simpa only [beq_iff_eq,Bool.and_eq_true] using
    requires_basis s (s.facts.1 == v && r.trigger s.facts.2) (branch r s.facts.2)

theorem each_clause (v : Anchor) (r : Rule α β) (s : Subject (Anchor × α)) :
    Rules.Clauses (s.governing = some true ∧ s.facts.1 = v ∧ r.trigger s.facts.2 = true)
      (r.exception s.facts.2 = true) (unavailable s) (.effect (r.ordinary s.facts.2))
      (.effect (r.special s.facts.2)) (decideFor v r s) := by
  change Rules.Clauses _ _ _ _ _ (applyWhen s _ _)
  simpa only [beq_iff_eq,Bool.and_eq_true] using apply_checked s
    (s.facts.1 == v && r.trigger s.facts.2) (r.exception s.facts.2)
    (r.ordinary s.facts.2) (r.special s.facts.2) (branch r s.facts.2) (fun _ => rfl)

def bind (ref : String) (r : Rule α β) (v : Anchor) (body : List (String × String)) : Printed :=
  ⟨ref,v,body,⟨guarded v r⟩⟩

-- Nominal calendar anniversaries. A missing day in the new month
-- is clipped. Court calendars, tolling and holidays are separate.
def months (d : Date) (n : Nat) : Date :=
  let e := ISO.afterMonths d n
  if e.valid then e
  else { e with day := if e.month != 2 then 30
    else if (Date.mk e.year 2 29).valid then 29 else 28 }

theorem leap_dates :
    months ⟨2024,2,29⟩ 12 = ⟨2025,2,28⟩ ∧ months ⟨2025,8,31⟩ 6 = ⟨2026,2,28⟩ := by decide +kernel

def withinDays (start n finish : Nat) := start ≤ finish && finish ≤ start+n
def withinMonths (d : Date) (n : Nat) (finish : Date) :=
  d.stamp ≤ finish.stamp && finish.stamp ≤ (months d n).stamp

structure Emergency where
  governorStateOfEmergencyInArea : Bool
  coveredReportReturnOrPayment : Bool
  issued : Date
  endedExclusive : Option Date
  decision : Date
  originalDue : Date
  agencyExtendedUntil : Option Date
  deriving Repr, FromJson, ToJson

def window (x : Emergency) :=
  x.issued.stamp ≤ x.decision.stamp && x.decision.stamp < (months x.issued 12).stamp &&
    !x.endedExclusive.any (fun d => d.stamp ≤ x.decision.stamp)

def mayExtend (x : Emergency) :=
  x.governorStateOfEmergencyInArea && x.coveredReportReturnOrPayment && window x

def received (x : Emergency) :=
  (x.agencyExtendedUntil.filter fun d => x.originalDue.stamp < d.stamp &&
    d.stamp ≤ (months x.originalDue 3).stamp)

structure Extension where
  departmentMayExtend : Bool
  lastPermittedDue : Date
  actualDue : Date
  requestWaivedHere : Bool
  deriving Repr, DecidableEq, ToJson

def emergency : Rule Emergency Extension :=
  overridden (fun x => !mayExtend x)
    (fun x => ⟨true,months x.originalDue 3,(received x).getD x.originalDue,(received x).isSome⟩)
    (fun x => ⟨false,x.originalDue,x.originalDue,false⟩)

theorem issuance_limits (x : Emergency) (w : (branch emergency x).requestWaivedHere = true) :
    x.governorStateOfEmergencyInArea ∧ x.coveredReportReturnOrPayment ∧
      x.decision.stamp < (months x.issued 12).stamp ∧
      x.originalDue.stamp < (branch emergency x).actualDue.stamp ∧
      (branch emergency x).actualDue.stamp ≤ (months x.originalDue 3).stamp := by
  simp only [branch,emergency,overridden] at w ⊢
  unfold mayExtend window received at *
  cases h : x.agencyExtendedUntil <;> simp [h,Option.filter] at * <;> grind

def extend (x : Emergency) : Except String Extension := do
  if !x.originalDue.valid2025 || !x.decision.valid || !x.issued.valid ||
    x.endedExclusive.any (fun d => !d.valid || d.stamp ≤ x.issued.stamp) ||
    x.agencyExtendedUntil.any (fun d => !d.valid) then throw "Check the original 2025 due date and emergency dates"
  if x.agencyExtendedUntil.isSome && (!mayExtend x || (received x).isNone) then
    throw "Extension unsupported by §6459.5, check dates, authority and any separate relief"
  return branch emergency x

def spring (granted : Bool) : Emergency :=
  ⟨true,true,⟨2025,1,7⟩,none,⟨2025,1,30⟩,⟨2025,1,31⟩,if granted then some ⟨2025,4,30⟩ else none⟩

-- Requirements for several distinct mandatory-relief provisions.
structure Cause where
  agencyFoundReasonableCauseBeyondControl : Bool
  ordinaryCare : Bool
  willfulNeglect : Bool
  seeksRelief : Bool
  factsUnderPenaltyOfPerjuryFiled : Bool
  deriving Repr, ToJson, FromJson

def excused (c : Cause) :=
  c.agencyFoundReasonableCauseBeyondControl && c.ordinaryCare && !c.willfulNeglect

def filingOutstanding (c : Cause) := c.seeksRelief && !c.factsUnderPenaltyOfPerjuryFiled

def eftPenalty (xref : String) : Rule (Bool × Cause) (String × Bool × Bool) :=
  ⟨(·.1),fun p => excused p.2,fun p => (xref,false,filingOutstanding p.2),
    fun p => (xref,true,filingOutstanding p.2)⟩

structure Cost where
  amountDueUnpaid : Bool
  mailedWarningThatIncludesFee : Option Date
  reasonableCollectionCost : Nat
  cause : Cause

def warned (c : Cost) := c.amountDueUnpaid &&
  c.mailedWarningThatIncludesFee.any fun d => d.stamp ≥ 20110101

structure Charge where
  requireFee : Bool
  maximum : Nat
  accruesInterest : Bool
  collectAndDepositLikeOrdinaryRevenue : Bool
  reliefStatementOutstanding : Bool

def fee : Rule Cost Charge :=
  ⟨warned,fun c => excused c.cause,
   fun c => ⟨true,c.reasonableCollectionCost,false,true,filingOutstanding c.cause⟩,
   fun c => ⟨false,0,false,true,filingOutstanding c.cause⟩⟩

theorem no_fee_interest (c : Cost) :
    (branch fee c).accruesInterest = false ∧ (branch fee c).maximum ≤ c.reasonableCollectionCost ∧
    ((branch fee c).requireFee = false ↔ excused c.cause) := by
  cases h : excused c.cause <;> simp [branch,fee,h]

-- An exception for consent or subpoena excuses only DISCLOSURE.
structure Preparer where
  chapterStartingAt : String
  preparesForPayOrInBusinessIncludingRelatedServices : Bool
  culpableDisclosureOfFurnishedInformation : Bool
  culpableUseOtherThanPreparingOrAssisting : Bool
  consentOrCompulsoryProcess : Bool
  lawOtherwiseProvides : Bool
  convicted : Bool

def prohibited (p : Preparer) :=
  !p.lawOtherwiseProvides && (p.culpableUseOtherThanPreparingOrAssisting ||
    (p.culpableDisclosureOfFurnishedInformation && !p.consentOrCompulsoryProcess))

inductive Offence where
  | noMisdemeanorHere | misdemeanor
  | fineOrImprisonmentOrBothPlusCosts (maxFineDollars maxYears : Nat)
  deriving DecidableEq

def secrecy (ch : String) : Rule Preparer Offence :=
  ⟨fun p => p.chapterStartingAt == ch && p.preparesForPayOrInBusinessIncludingRelatedServices,
    fun p => !prohibited p, fun p => if p.convicted then .fineOrImprisonmentOrBothPlusCosts 1000 1 else .misdemeanor,
    fun _ => .noMisdemeanorHere⟩

theorem independent_use (p : Preparer) (consent : p.consentOrCompulsoryProcess)
    (none : p.lawOtherwiseProvides = false) :
    prohibited p = p.culpableUseOtherThanPreparingOrAssisting := by simp [prohibited,consent,none]

structure Earnings where
  relatedPublicOrPrivateEmployerOrderOrDocument : Bool
  coveredEmployerReturn706126 : Bool
  employerConsents : Bool
  onOrAfterEffectiveDate : Bool

structure ElectronicAuthority where
  serviceAllowed : Bool
  receiptAllowed : Bool
  hasForceOfArticle4 : Bool

def withholding : Rule Earnings ElectronicAuthority :=
  whenTrue (·.onOrAfterEffectiveDate) (fun x =>
    ⟨x.relatedPublicOrPrivateEmployerOrderOrDocument && x.employerConsents,x.coveredEmployerReturn706126,true⟩)

def partnership : Rule (Bool × Bool) Bool :=
  -- At application or issuance of the permit/license/registration,
  -- agreement furnished AND it requires all assets in partnership name.
  -- True removes this exemption from Corp. Code §16307(c),(d).
  all (fun t => t.1 && t.2)

def adjustCCPI (current previous : Nat) : Bool := 100*current > 105*previous

def levyAdjustment : Rule (Nat × Nat) Bool :=
  -- CCP §§703.010 ff. Repeat for the applicable prior adjustment.
  whenTrue (fun p => p.2 > 0) (fun p => adjustCCPI p.1 p.2)

theorem no_five_point_trigger (n : Nat) : adjustCCPI (105*n) (100*n) = false := by
  unfold adjustCCPI; simp; omega

def administer : Rule Bool (Bool × Bool) :=
  -- Context exception changes scope, not the duty to administer.
  overridden id (fun _ => (true,true)) (fun _ => (true,false))

def definitions : Rule Bool Bool := overridden id (fun _ => true) (fun _ => false)

def serviceProof : Rule (Bool × Bool) (Bool × Bool) :=
  -- Official certificate of mail/personal notice → prima facie only.
  -- No contrary specification → either deficiency-service method.
  all (fun t => (t.1,!t.2))

def electronicFiling : Rule (Bool × Bool × Bool) (Bool × Bool) :=
  -- Required electronic document → prescribed filing/authentication.
  -- A taxpayer's otherwise signable, conforming filing is a signed
  -- original also upon reproduction. Electronic media is open-ended.
  whenTrue (·.1) (fun t => (true,t.2.1 && t.2.2))

def deathNotice : Rule (Bool × Bool × Bool × Date) Date :=
  -- Lifetime deficiency, proper written form, fiduciary or person
  -- liable for any share, request date.
  whenTrue (fun t => t.1 && t.2.1 && t.2.2.1) (fun t => months t.2.2.2 4)

end TaxLaw.Procedure
