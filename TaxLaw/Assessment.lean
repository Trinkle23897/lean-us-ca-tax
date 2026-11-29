import TaxLaw.RollExtension

namespace TaxLaw.Realty
open California California.Property Lean

/-! January 1, 2025 annual lien date. Use a different computation for a
    supplemental assessment. Units for the bill are always cents. -/
inductive Occupation where
  | principal
  | rentedOrVacantOrBuildingOrSecondHome
  | damaged (receiving temporary intendsReturn : Bool)
  | destroyed (qualifiedBefore declaredEmergency sameOwnership rebuildAndReturn : Bool)
  | careFacility (receiving wouldOccupy intendsReturn letToNonfamily : Bool)
  deriving ToJson, FromJson, Repr

def occupied : Occupation → Bool
  | .principal => true
  | .rentedOrVacantOrBuildingOrSecondHome => false
  | .damaged r t intent => r && t && intent
  | .destroyed previous emergency unchanged intent => previous && emergency && unchanged && intent
  | .careFacility r would intent outside => r && would && intent && !outside

theorem disaster_exception (prior declared same rebuild : Bool) :
    occupied (.destroyed prior declared same rebuild) = true ↔
      prior = true ∧ declared = true ∧ same = true ∧ rebuild = true := by
  simp [occupied, and_assoc]

theorem care_lease (r home intent : Bool) :
    occupied (.careFacility r home intent true) = false := by simp [occupied]

inductive FilingTime where
  | carried | notFiled
  /-- Legally deemed filing time after any mailing provisions. Deadlines
      are supplied after county holiday/closure and extension adjustments. -/
  | filed (on : Date) (byFivePM : Bool) (fullDeadline partialDeadline : Date)
  deriving Repr, ToJson, FromJson

def filingExemption : FilingTime → Exemption
  | .carried => .homeowner
  | .notFiled => .none
  | .filed d before full last =>
    if d.stamp < full.stamp || (d == full && before) then .homeowner
    else if d.stamp ≤ last.stamp then .homeownerLate else .none

def homeowner (owner veteranClaim : Bool) (use : Occupation) (when : FilingTime) :=
  if owner && !veteranClaim && occupied use then filingExemption when else .none

theorem veteran_bar (owner : Bool) (u : Occupation) (when : FilingTime) :
    homeowner owner true u when = .none := by simp [homeowner]

theorem after_deadline (file full last : Date) (atFive : Bool)
    (h : full.stamp < file.stamp) (j : file.stamp ≤ last.stamp) :
    filingExemption (.filed file atFive full last) = .homeownerLate := by
  have ne : file ≠ full := by intro eq; subst file; omega
  simp [filingExemption, Nat.not_lt.mpr (Nat.le_of_lt h), ne, j]

inductive Exemptions where
  | ordinary (owner : Bool) (occupation : Occupation) (time : FilingTime)
  | disabledVeteran (eligibleFullTimelyClaim : Bool) (income : Nat) (lowIncomeClaim : Bool)
  | none
  deriving Repr, ToJson, FromJson

structure Lien where
  base : Base
  market : Nat
  exemption : Exemptions
  approvedDebtPPM : Nat
  directChargesCents : Nat
  deriving Repr, ToJson, FromJson

def annual (r : Lien) : Except String Bill := do
  let selected ← match r.exemption with
    | .ordinary own use t => do
      if let .filed filed _ full last := t then
        if ![filed,full,last].all Date.valid || full.stamp < 20250215 || last.stamp < 20251210 ||
            last.stamp < full.stamp then throw "Review county-adjusted dates for the 2025 roll"
      pure (homeowner own false use t)
    | .disabledVeteran qualifies income low =>
      if qualifies then pure (.disabledVeteran income low)
      else throw "Review entitlement, partial veteran claim or homeowners' alternative"
    | .none => pure .none
  return CountyCharge.secured ⟨r.base,r.market,selected,r.approvedDebtPPM,r.directChargesCents⟩

/-- §75.41. For each roll, the before and after values are the actual
    taxable values, after exemptions. Multiple changes, refunds limited by
    prior payments, and direct charges are separate. -/
structure Roll where
  previousTaxableDollars : Nat
  revisedTaxableDollars : Nat
  totalAdValoremPPM : Nat
  deriving Repr, ToJson, FromJson

def delta (r : Roll) (percent : Nat) : Int :=
  let difference := (r.revisedTaxableDollars : Int) - r.previousTaxableDollars
  let cents := ppm (difference.natAbs * percent) r.totalAdValoremPPM
  if difference < 0 then -(cents : Int) else cents

theorem no_change (r : Roll) (p : Nat) (h : r.previousTaxableDollars = r.revisedTaxableDollars) :
    delta r p = 0 := by simp [delta, ppm, h]

theorem supplemental_signs (r : Roll) (pct : Nat) :
    (r.previousTaxableDollars ≤ r.revisedTaxableDollars → 0 ≤ delta r pct) ∧
    (r.revisedTaxableDollars < r.previousTaxableDollars → delta r pct ≤ 0) := by
  simp only [delta]; split <;> omega

structure Supplement where
  event : Date
  current : Option Roll
  forthcoming : Option Roll
  deriving Repr, ToJson, FromJson

structure SupplementalBill where
  currentPercent : Nat
  forthcomingPercent : Nat
  currentCents : Int
  forthcomingCents : Int
  totalChangeCents : Int
  deriving Repr, ToJson

def forRoll (o : Option Roll) (pct : Nat) : Except String Int := do
  if pct = 0 then
    if o.isSome then throw "Unexpected roll for this month"
    return 0
  let some r := o | throw "An affected assessment roll is missing"
  return delta r pct

def supplement (r : Supplement) : Except String SupplementalBill := do
  let some (a,b) := supplemental r.event | throw "Invalid 2025 event"
  let current ← forRoll r.current a
  let upcoming ← forRoll r.forthcoming b
  return ⟨a,b,current,upcoming,current+upcoming⟩

/-- Ordinary §75.43(c) limit, independent of the negative assessment. -/
def refund (requested paid lawfullyDue : Nat) := min requested (paid-lawfullyDue)

theorem paid_limit (claimed paid due : Nat) :
    refund claimed paid due ≤ paid ∧ (paid ≤ due → refund claimed paid due = 0) := by
  unfold refund; omega

end TaxLaw.Realty
