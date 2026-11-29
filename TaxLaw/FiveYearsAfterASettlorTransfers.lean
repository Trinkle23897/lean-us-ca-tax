import TaxLaw.TransfersOfTrustInterests
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)

/-- Separate facts for two distinct five-year rules. The first
    is about the nonresident transferor; the second tests one
    beneficiary's status for one transfer. -/
structure Incoming where
  transferred : Date
  grantorResidencyStartIfFormerNonresident : Option Date
  firstUSDateOfCurrentUSBeneficiary : Option Date
  deriving Repr, FromJson, ToJson

def anniversary679 (s : Incoming) := ISO.afterMonths s.transferred 60
def incomingValid (s : Incoming) :=
  s.transferred.valid && (anniversary679 s).valid &&
  s.grantorResidencyStartIfFormerNonresident.all Date.valid &&
  s.firstUSDateOfCurrentUSBeneficiary.all Date.valid

def fiveYearLimits (x : Incoming) : Option (Option Date × Bool) :=
  if !incomingValid x then none else
    let limit := (anniversary679 x).stamp
    some (x.grantorResidencyStartIfFormerNonresident.filter
            (fun d => d.stamp>x.transferred.stamp && d.stamp≤limit),
          x.firstUSDateOfCurrentUSBeneficiary.any (fun d => d.stamp≤limit))

def GrantorArrives (x : Incoming) (d : Date) :=
     x.grantorResidencyStartIfFormerNonresident=some d ∧
       x.transferred.stamp<d.stamp ∧ d.stamp≤(anniversary679 x).stamp

theorem separate_residency_clocks (x : Incoming) (v : Option Date × Bool) :
    fiveYearLimits x=some v ↔ incomingValid x ∧
      (∀ d, v.1=some d ↔ GrantorArrives x d) ∧
      (v.2 ↔ ∃ d, x.firstUSDateOfCurrentUSBeneficiary=some d ∧
                       d.stamp≤(anniversary679 x).stamp) := by
  have filters (s t : Option Date) (f : Date → Bool) :
      s.filter f=t ↔ ∀ d, t=some d ↔ s=some d ∧ f d := by
    constructor
    · rintro rfl d; exact Option.filter_eq_some_iff
    · intro h; exact Option.ext fun d => Option.filter_eq_some_iff.trans (h d).symm
  obtain ⟨d,k⟩ := v
  cases u : x.firstUSDateOfCurrentUSBeneficiary <;>
    simp [fiveYearLimits,u,GrantorArrives,filters] <;> grind

def arrivingOn (day : Nat) : Incoming :=
   ⟨⟨2020,6,1⟩,some ⟨2025,6,day⟩,some ⟨2025,6,day⟩⟩

theorem both_five_year_boundaries :
   fiveYearLimits (arrivingOn 1)=some (some ⟨2025,6,1⟩,true) ∧
   fiveYearLimits (arrivingOn 2)=some (none,false) := by decide +kernel
end TaxLaw.FiduciaryLaw
