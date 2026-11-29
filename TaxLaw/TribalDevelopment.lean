import TaxLaw.TribalHistory
namespace TaxLaw.Tribal
open Lean
-- §7871(f). Confirm an allocation covering the issuer and its
-- program, available on the date of issuance. These facts require
-- allocation and designation records. Controlled and pooled issuers
-- require an independently substantiated permission.
structure Allocation where
  secretaryAwardAfterConsultation : Bool
  publishedLimitsAndIssuerAuthorityCertified : Bool
  awardedToGovernmentIncludingThisIssue : Nat
  otherNationalAllocations : Nat
  governmentFaceAlreadyUsed : Nat
  faceDesignatedNow : Nat
  deriving Repr,ToJson,FromJson

def available (f : Allocation) :=
  f.secretaryAwardAfterConsultation && f.publishedLimitsAndIssuerAuthorityCertified &&
    f.awardedToGovernmentIncludingThisIssue+f.otherNationalAllocations ≤ 2000000000 &&
    f.governmentFaceAlreadyUsed+f.faceDesignatedNow ≤ f.awardedToGovernmentIncludingThisIssue

structure Designation where
  validIssuanceAndDesignationByGovernment : Bool
  amountAuthority : Allocation
  anyProceedsForBuildingHousingGamingIIorIII : Bool
  anyProceedsForOtherGamingProperty : Bool
  anyFacilityOutside168j6Reservation : Bool
  deriving Repr,ToJson,FromJson

def barred (d : Designation) :=
  d.anyProceedsForBuildingHousingGamingIIorIII || d.anyProceedsForOtherGamingProperty ||
    d.anyFacilityOutside168j6Reservation

-- §146 never enters the hypothetical §103 answer for a TED bond.
-- §141 treats this issuer and its instrumentalities as the state.
def hypothetical (b : Alt.Bond) (meets147 : Bool) : Alt.Bond :=
  {b with stateLocalDebt := true, meets146and147WhichApply := meets147}

def approved (d : Designation) (b : Alt.Bond) (meets147 : Bool) :=
  d.validIssuanceAndDesignationByGovernment && d.amountAuthority.faceDesignatedNow > 0 &&
    available d.amountAuthority && !barred d && Alt.exempt103 (hypothetical b meets147)

theorem restrictions (d : Designation) (b : Alt.Bond) (meets147 : Bool)
    (ok : approved d b meets147) :
    let a := d.amountAuthority
    a.governmentFaceAlreadyUsed + a.faceDesignatedNow + a.otherNationalAllocations ≤ 2000000000 ∧
    a.faceDesignatedNow ≤ a.awardedToGovernmentIncludingThisIssue - a.governmentFaceAlreadyUsed ∧
    d.validIssuanceAndDesignationByGovernment ∧ ¬d.anyProceedsForBuildingHousingGamingIIorIII ∧
    ¬d.anyProceedsForOtherGamingProperty ∧ ¬d.anyFacilityOutside168j6Reservation ∧
    Alt.exempt103 (hypothetical b meets147) := by
  simp only [approved,available,barred,Bool.and_eq_true,decide_eq_true_eq] at ok
  grind

theorem development_ignores_146 (d : Designation) (b : Alt.Bond) (otherwise : Bool) :
    approved d {b with meets146and147WhichApply := false} otherwise =
    approved d {b with meets146and147WhichApply := true} otherwise := rfl

theorem no_gaming_exception (d : Designation) (b : Alt.Bond) (z : Bool) (bad : barred d) :
    approved d b z = false := by simp [approved,bad]
end TaxLaw.Tribal
