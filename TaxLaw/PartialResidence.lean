import TaxLaw.ResidenceExceptions
namespace TaxLaw.Rebuilding
open Lean
open Home
-- Reg. §1.121-3(f). The two family categories apply only to a
-- sale for reasons of health. Distant relations alone do not meet
-- the employment or personal event safe harbors.
inductive Person where
  | taxpayer | spouse | coOwner | sameHousehold
  | listedRelativeOfQualifyingPerson | descendantOfTaxpayerGrandparent | unrelated
  deriving DecidableEq, Repr, FromJson, ToJson

def personally (p : Person) :=
  p == .taxpayer || p == .spouse || p == .coOwner || p == .sameHousehold

inductive Occurrence where
  | dies | cessationFor85Benefits | jobChangeCannotAffordHousingAndEssentials
  | decreeDivorceOrLegalSeparation | multipleBirthsOnePregnancy
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Evidence where
  | none
  | move (who : Person) (duringOwnershipUse : Bool)
      (oldDistance : Option Nat) (newDistance : Nat) (primaryOnFacts : Option Bool)
  | health (who : Person) (illnessTreatmentOrCare : Bool)
      (doctor213Recommends : Bool) (primaryOnFacts : Option Bool)
  | involuntaryDuringOwnershipUse
  | casualtyToResidenceDuringOwnershipUse
  | event (who : Person) (whenOwnedAndUsed : Bool) (kind : Occurrence)
      (otherwiseUnforeseenPrimary : Option Bool)
  | commissionerDetermined
  | unforeseen (primaryNotPreferenceOrEnrichment : Option Bool)
  deriving Repr, FromJson, ToJson

def qualify (kind : Cause) (harbor : Bool) (primary : Option Bool) :=
  if harbor then some kind else primary.map fun valid => if valid then kind else .none

def reason : Evidence → Option Cause
  | .none => some .none
  | .move w both old new main =>
    if personally w then qualify .employment (both && old.getD 0 + 50 ≤ new) main else some .none
  | .health w necessary advised main =>
    if w != .unrelated && necessary then qualify .health advised main else some .none
  | .involuntaryDuringOwnershipUse | .casualtyToResidenceDuringOwnershipUse | .commissionerDetermined =>
    some .unforeseen
  | .event w during _ primary => qualify .unforeseen (personally w && during) primary
  | .unforeseen primary => qualify .unforeseen false primary

theorem employment_reason (w : Person) (during : Bool) (old : Option Nat) (n : Nat) (fact : Option Bool) :
    reason (.move w during old n fact) = some .employment ↔
      personally w ∧ ((during ∧ old.getD 0 + 50 ≤ n) ∨ fact = some true) := by
  cases fact <;> simp [reason,qualify] <;> grind

theorem treatment_reason (w : Person) (ill doctor : Bool) (facts : Option Bool) :
    reason (.health w ill doctor facts) = some .health ↔
    w ≠ .unrelated ∧ ill ∧ (doctor ∨ facts = some true) := by
  cases facts <;> simp [reason,qualify] <;> grind

theorem unanticipated (w : Person) (d : Bool) (e : Occurrence) :
    (reason (.event w d e none) = some .unforeseen ↔ personally w ∧ d) ∧
    reason (.unforeseen (some false)) = some .none ∧
    reason .involuntaryDuringOwnershipUse = some .unforeseen := by
  simp [reason,qualify]

inductive Count where | days | months deriving Repr, DecidableEq, ToJson, FromJson
def twoYears : Count → Nat | .days => 730 | .months => 24

-- Single person with a qualifying reason. Fractions stay exact
-- through the joint computation. Each measurement uses one unit.
def fractionCeiling (measure : Count) (owned used sincePrev : Nat) :=
  (250000*min (twoYears measure) (min owned (min used sincePrev)),twoYears measure)

theorem partial_limits (u : Count) (own use prior : Nat) :
    let x := fractionCeiling u own use prior
    0 < x.2 ∧ x.1 ≤ 250000*x.2 ∧
    (own = 0 ∨ use = 0 ∨ prior = 0 → x.1 = 0) := by
  cases u <;> simp [fractionCeiling,twoYears] <;> omega

theorem reduced (ca : Bool) (p : Occupant) (own : Nat) (fail : full ca own p = false)
    (cause : p.reason ≠ .none) :
    250000*numerator ca own p = (fractionCeiling .months own (Home.residence p) p.sincePreviousExclusion).1 := by
  rw [partial_election ca own p fail cause]; rfl
end TaxLaw.Rebuilding
