import TaxLaw.PreviousFamily
import TaxLaw.VeteranClaim
import TaxLaw.VeteranTimeliness
namespace TaxLaw.RealLaw
open Lean
open Relief (ClaimantCase EligibleShare)
-- The ordinary principal-residence and care cases match in the two
-- versions. The express disaster clause is confined to the amendment.
-- No independent claim of entitlement under another section.
def veteranUse (earlier : Bool) (x : ClaimantCase) :=
  match x.occupation with
  | .destroyed .. =>
    if earlier then some false else Relief.veteranPresent x.claimant x.occupation
  | _ => Relief.veteranPresent x.claimant x.occupation
def evidence (x : ClaimantCase) := x.applicableTextConfirmed && x.timelyBasicClaimAndEvidence &&
  x.eligibleOwnershipCents ≤ x.assessedCents
def requestedAmount (x : ClaimantCase) :=
  if x.annualHouseholdIncome ≤ 78718 ∧ x.annualLowIncomeClaim then 26295000 else 17529800
def forVeteran (x : ClaimantCase) (d u : Bool) : EligibleShare :=
  let yes := d && u && x.eligibleOwnershipCents > 0
  let part := if yes then California.Property.exemptCents
        (.disabledVeteran x.annualHouseholdIncome x.annualLowIncomeClaim) x.eligibleOwnershipCents else 0
  ⟨yes,part,x.assessedCents-part,yes⟩
def veteranAmount (earlier : Bool) (x : ClaimantCase) : Option EligibleShare := do
  if !evidence x then none else
  let d ← Relief.meets x.claimant
  let u ← veteranUse earlier x
  return forVeteran x d u
def CorrectShare (x : ClaimantCase) (d u : Bool) (s : EligibleShare) :=
  (s.allowed = true ↔ d ∧ u ∧ 0 < x.eligibleOwnershipCents) ∧
  s.anotherHomeownerExemptionBarred = s.allowed ∧
  s.exemptCents = (if s.allowed then min x.eligibleOwnershipCents (requestedAmount x) else 0) ∧
  s.exemptCents + s.otherwiseTaxableCents = x.assessedCents
theorem proportional_ceiling (x : ClaimantCase) (ok : evidence x) (d u : Bool) (e : EligibleShare) :
    forVeteran x d u = e ↔ CorrectShare x d u e := by
  have maximum : x.eligibleOwnershipCents ≤ x.assessedCents := by grind [evidence]
  have money : California.Property.exemptCents
      (.disabledVeteran x.annualHouseholdIncome x.annualLowIncomeClaim) x.eligibleOwnershipCents =
      min x.eligibleOwnershipCents (requestedAmount x) := by
        simp [California.Property.exemptCents,requestedAmount,and_comm,Nat.min_comm]
  obtain ⟨y,a,b,z⟩ := e
  have a : (d && u && x.eligibleOwnershipCents > 0) = true ↔ d ∧ u ∧ 0 < x.eligibleOwnershipCents := by
    simp [and_assoc]
  simp only [CorrectShare,forVeteran,money,EligibleShare.mk.injEq,←a]
  cases y <;> cases d && u && x.eligibleOwnershipCents > 0 <;> simp <;> grind
theorem annual_veteran (old : Bool) (x : ClaimantCase) (v : EligibleShare) :
    veteranAmount old x = some v ↔ evidence x ∧
    ∃ d u, Relief.meets x.claimant = some d ∧ veteranUse old x = some u ∧ CorrectShare x d u v := by
  unfold veteranAmount
  by_cases h : evidence x
  · simp [h,Option.bind_eq_some_iff,proportional_ceiling x h]
  · simp [h]
def destroyedVet : ClaimantCase :=
  {Relief.veteran 78718 700000 with occupation:=.destroyed true true true true}
theorem different_emergency_rules :
  (veteranAmount true destroyedVet).map (·.exemptCents) = some 0 ∧
  (veteranAmount false destroyedVet).map (·.exemptCents) = some 26295000 ∧
  (veteranAmount false {destroyedVet with annualHouseholdIncome:=78719}).map (·.exemptCents) = some 17529800 :=
  by decide +kernel

-- Only an EXPRESS disapplication in §17220. Absence does not imply adoption.
inductive SaltObject where
  | incomeWarExcess | generalSales | federalLimit | chapter105to107orPart11 | realTax
  deriving DecidableEq,Repr,ToJson,FromJson
def expresslyOmitted (old : Bool) : SaltObject → Bool
  | .federalLimit => !old
  | .realTax => false
  | _ => true
theorem specified_object (old : Bool) (c : SaltObject) (b : Bool) :
    some (expresslyOmitted old c) = some b ↔
      (b = true ↔ c = .incomeWarExcess ∨ c = .generalSales ∨ c = .chapter105to107orPart11 ∨
            (c = .federalLimit ∧ old = false)) := by
   cases c <;> cases old <;> cases b <;> decide +kernel
end TaxLaw.RealLaw
