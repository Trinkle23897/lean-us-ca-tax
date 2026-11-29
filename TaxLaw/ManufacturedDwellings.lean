import TaxLaw.AdjustedReceipts
namespace TaxLaw.GoodsLaw
open Lean
structure School where
   compliantWithStateSchoolConstructionLaw : Bool
   structuralSafetyArchitectApproval : Bool
   whollyOrSubstantiallyManufacturedOffsite : Bool
   forInstallationOnDistrictOrCommunityCollegeOwnedOrLeasedSite : Bool
   retailerPlaceOfBusiness7205 : Nat
   includesInstallation : Bool
   permanentFoundation : Bool
   consumerPrice : Nat
   deriving Repr,ToJson,FromJson
-- Store exact 1/100 of the stated unit, before local rounding.
def modulesAndSite (x : School) :=
   if x.compliantWithStateSchoolConstructionLaw && x.structuralSafetyArchitectApproval &&
     x.whollyOrSubstantiallyManufacturedOffsite && x.forInstallationOnDistrictOrCommunityCollegeOwnedOrLeasedSite
   then some (40*x.consumerPrice,x.retailerPlaceOfBusiness7205) else none
theorem retailer_school_situs (x : School) (v : Option (Nat × Nat)) :
    some (modulesAndSite x) = some v ↔ ∀ q, v = some q ↔
    x.compliantWithStateSchoolConstructionLaw ∧ x.structuralSafetyArchitectApproval ∧
    x.whollyOrSubstantiallyManufacturedOffsite ∧ x.forInstallationOnDistrictOrCommunityCollegeOwnedOrLeasedSite ∧
    5*q.1 = 2*(100*x.consumerPrice) ∧ q.2=x.retailerPlaceOfBusiness7205 := by
    apply givesOption;rintro ⟨a,b⟩;simp [modulesAndSite];grind
structure Housing where
   concealedOffsiteResidentialOrCareComponent : Bool
   compliantCommissionRulesOrLocalInspectionAtManufacture : Bool
   modularSectionalOrHabitableCore : Bool
   mobilehome18008 : Bool
   lumberOnlyShareIfPrecut : Option (Nat × Nat)
   panelizedIncompletePackage : Bool
   separatePorchOrAwning : Bool
   consumerPrice : Nat
   writtenCertificateToRetailer : Bool
   useDeviates : Bool
   deriving Repr,ToJson,FromJson
def readyHousing (p : Housing) := p.lumberOnlyShareIfPrecut.all fun r => 0<r.2 && r.1≤r.2
def manufactured (x : Housing) :=
    ((x.concealedOffsiteResidentialOrCareComponent && x.compliantCommissionRulesOrLocalInspectionAtManufacture) ||
      x.modularSectionalOrHabitableCore) && !x.mobilehome18008 && !x.panelizedIncompletePackage &&
      !x.separatePorchOrAwning && !x.lumberOnlyShareIfPrecut.any (fun r => 2*r.1 > r.2)
def QualifyingFactory (q : Housing) :=
    (q.modularSectionalOrHabitableCore ∨
     (q.concealedOffsiteResidentialOrCareComponent ∧ q.compliantCommissionRulesOrLocalInspectionAtManufacture)) ∧
     ¬q.panelizedIncompletePackage ∧ ¬q.mobilehome18008 ∧ ¬q.separatePorchOrAwning ∧
    ∀ s, q.lumberOnlyShareIfPrecut = some s → 2*s.1 ≤ s.2
theorem four_exclusions (q : Housing) : manufactured q ↔ QualifyingFactory q := by
   cases h : q.lumberOnlyShareIfPrecut <;> simp [manufactured,QualifyingFactory,h] <;> grind
def dwell (q : Housing) : Option (Option (Nat × Nat)) :=
   if !readyHousing q then none
   else some (if manufactured q then some (40*q.consumerPrice,if q.writtenCertificateToRetailer && q.useDeviates
                      then 60*q.consumerPrice else 0) else none)
def Restored (x : Housing) (v : Nat × Nat) :=
    QualifyingFactory x ∧ v.1=40*x.consumerPrice ∧
     (if x.writtenCertificateToRetailer ∧ x.useDeviates then v.1+v.2=100*x.consumerPrice else v.2=0)
theorem housing_and_recovery (x : Housing) (v : Option (Nat × Nat)) :
    dwell x = some v ↔ readyHousing x ∧
     ((v = none ∧ ¬QualifyingFactory x) ∨ ∃ w, v = some w ∧ Restored x w) := by
    cases v with
    | none => simp [dwell,←four_exclusions]
    | some u =>
      obtain ⟨a,b⟩ := u
      simp [dwell,Restored,←four_exclusions];grind
end TaxLaw.GoodsLaw
