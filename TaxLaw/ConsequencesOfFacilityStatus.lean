import TaxLaw.CommunitiesAndFacilityBonds
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
structure Refunding where
 originalOrChainDesignated : Bool
 outstanding : Nat
 refundIssued : Date
 newPrincipal : Nat
 redemption : Date
 deriving Repr,ToJson,FromJson
/-- Exclude successful refundings from the aggregate designated
    face amount. Assumes redemption on or after issue. -/
def preserves (x : Refunding) :=
 if x.refundIssued.valid && x.redemption.valid && civilDay x.refundIssued≤civilDay x.redemption then
   some (x.originalOrChainDesignated && x.newPrincipal≤x.outstanding &&
     civilDay x.redemption≤civilDay x.refundIssued+90)
 else none
theorem within_ninety (x : Refunding) (v : Bool) :
 preserves x=some v ↔ x.refundIssued.valid ∧ x.redemption.valid ∧ civilDay x.refundIssued≤civilDay x.redemption ∧
 (v=true ↔ x.originalOrChainDesignated ∧ x.newPrincipal≤x.outstanding ∧
      civilDay x.redemption-civilDay x.refundIssued≤90) := by
 cases v<;>simp [preserves] <;>grind
structure EndUse where
 financedByEligibleBond : Bool
 facilityOrBusinessCeased : Bool
 onlyExpirationOrRevocation : Bool
 causedByBankruptcy : Bool
 date : Date
 accrual : Date
 deriving Repr,ToJson,FromJson
def loses (p : EndUse) :=
 p.financedByEligibleBond && p.facilityOrBusinessCeased && !p.onlyExpirationOrRevocation && !p.causedByBankruptcy
def nondeductible (p : EndUse) :=
 if p.date.valid && p.accrual.valid then some (loses p && p.accrual.year≥p.date.year) else none
theorem calendar_year_start (p : EndUse) (v : Bool) :
 nondeductible p=some v ↔ p.date.valid ∧ p.accrual.valid ∧
 (v=true ↔ p.financedByEligibleBond ∧ p.facilityOrBusinessCeased ∧ ¬p.onlyExpirationOrRevocation ∧
      ¬p.causedByBankruptcy ∧ p.date.year≤p.accrual.year) := by
 cases v <;>simp [nondeductible,loses,and_assoc] <;>grind
def ceased (failed : Bool) : EndUse := ⟨true,true,false,failed,⟨2025,9,24⟩,⟨2025,1,19⟩⟩

structure Exemptions where
 exemptFacility : Bool
 landRestriction147c1AAnd147dLifted : Bool
 omitsVolumeCap146 : Bool
 countedTowardOtherIssues : Bool
 deriving Repr,DecidableEq,ToJson
def waivers (p : Bond) :=
 (designated p).map fun (a,b)=> Exemptions.mk a a b (a && !b)
theorem separate_caps (q : Bond) (v : Exemptions) :
 waivers q=some v ↔ designated q=some (v.exemptFacility,v.omitsVolumeCap146) ∧
 v.landRestriction147c1AAnd147dLifted=v.exemptFacility ∧
 (v.countedTowardOtherIssues=true ↔ v.exemptFacility ∧ ¬v.omitsVolumeCap146) := by
 cases v;cases h:designated q <;>simp [waivers,h]
 rename_i a; rcases a with ⟨b,c⟩;simp;grind
end TaxLaw.StockExclusionLaw
