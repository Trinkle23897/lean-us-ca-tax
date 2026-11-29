import TaxLaw.ReasonsToPayDeferred
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- 26 CFR 1.409A-3(i)(5), statutory-payment events using the
    default regulatory thresholds. One identified person or group,
    with ownership and twelve-month totals already attributed. -/
inductive ControlEvent where
  | shares (voteAfterBP valueAfterBP voteAcquiredOverTwelveMonthsBP : Nat)
      (sameHolderAlreadyHadOwnershipOrEffectiveControl : Bool)
  | board (size unendorsedReplacementsInTwelveMonths : Nat) (corporateMajorityShareholder : Bool)
  | assets (grossFairValueAcquiredInTwelveMonths entireGrossFairValueBefore : Nat)
      (excludedRelatedTransfer : Bool)
  deriving Repr, ToJson, FromJson

def control : ControlEvent → Option Bool
  | .shares v f earned prior =>
      if v > 10000 ∨ f > 10000 ∨ earned > 10000 then none
      else some (!prior && (v > 5000 || f > 5000 || earned ≥ 3000))
  | .board size replaced majority =>
      if size = 0 ∨ replaced > size then none else some (!majority && size < 2*replaced)
  | .assets part whole related =>
      if whole = 0 then none else some (!related && 5*part ≥ 2*whole)

def ControlTest (v : Bool) : ControlEvent → Prop
  | .shares votes value earned prior =>
     max votes value ≤ 10000 ∧ earned ≤ 10000 ∧
        (v = true ↔ ¬prior ∧ (5000 < max votes value ∨ 3000 ≤ earned))
  | .board size replaced majority =>
     0 < size ∧ replaced ≤ size ∧ (v = true ↔ ¬majority ∧ size-replaced < replaced)
  | .assets part whole related =>
     0 < whole ∧ (v = true ↔ ¬related ∧ 40*whole ≤ 100*part)

theorem new_control_required (x : ControlEvent) (v : Bool) :
    control x = some v ↔ ControlTest v x := by
  cases x <;> cases v <;> simp [control,ControlTest] <;> grind

inductive Occasion where
  | leave (employee : Separation)
  | disabledOn (day : Date) (facts : Disability)
  | death (day : Date)
  | scheduled (day : Date) (timeSetAtDeferral : Bool)
  | changeOn (day : Date) (facts : ControlEvent)
  | hardshipOn (day : Date) (facts : Emergency)
  | unrelated
  deriving Repr, ToJson, FromJson

def reason : Occasion → Reason
  | .leave _ => .separation | .disabledOn .. => .disability | .death _ => .death
  | .scheduled .. => .schedule | .changeOn .. => .companyChange | .hardshipOn .. => .emergency
  | .unrelated => .unlisted

def onset : Occasion → Option (Date × Bool)
  | .leave p => (releaseDate p).map (fun d => (d,true))
  | .disabledOn d x => some (d,disabled x)
  | .death d => some (d,true)
  | .scheduled d set => some (d,set)
  | .changeOn d x => (control x).map (fun qualifies => (d,qualifies))
  | .hardshipOn d x => (checkEmergency x).map (fun pair => (d,pair.2))
  | .unrelated => none

structure Payment where
  occasion : Occasion
  earliestAllowedOrActualDate : Date
  legalEventAndRemainingTimingFactsEstablished : Bool
  accelerated : Bool
  accelerationPermittedByRegulation : Bool
  /-- For example, a specific domestic relations order, §1.409A-3(j)(4). -/
  separateRegulatoryExceptionToDistributionRule : Bool
  deriving Repr, ToJson, FromJson

def onOrAfter (x : Payment) : Option Bool :=
  if x.separateRegulatoryExceptionToDistributionRule then some true
  else if reason x.occasion == .unlisted then some false
  else do
    let (d,ok) ← onset x.occasion
    if !d.valid then none else return ok && d.stamp ≤ x.earliestAllowedOrActualDate.stamp

def permittedPayment (x : Payment) : Option Bool :=
  if x.legalEventAndRemainingTimingFactsEstablished && x.earliestAllowedOrActualDate.valid then
    (onOrAfter x).map (fun timely => timely && (!x.accelerated || x.accelerationPermittedByRegulation))
  else none

theorem two_separate_timing_tests (x : Payment) (v : Bool) :
    permittedPayment x = some v ↔ x.legalEventAndRemainingTimingFactsEstablished ∧
      x.earliestAllowedOrActualDate.valid ∧
      (onOrAfter x).isSome ∧
      (v = true ↔ onOrAfter x = some true ∧ (x.accelerated → x.accelerationPermittedByRegulation)) := by
  cases v <;> cases h : onOrAfter x <;> simp [permittedPayment,h] <;> grind

theorem authorized_payment (x : Payment) :
    onOrAfter x = some true ↔ x.separateRegulatoryExceptionToDistributionRule ∨
      (reason x.occasion ≠ .unlisted ∧ ∃ d, onset x.occasion = some (d,true) ∧ d.valid ∧
                d.stamp ≤ x.earliestAllowedOrActualDate.stamp) := by
  cases u : onset x.occasion with
  | none => simp [onOrAfter,u]
  | some t =>
    obtain ⟨d,b⟩ := t
    cases b <;> simp [onOrAfter,u] <;> grind

def officerAfter (day : Nat) : Payment :=
  ⟨.leave (keyOfficer none),⟨2025,7,day⟩,true,false,false,false⟩
end TaxLaw.RetirementLaw
