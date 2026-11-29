import TaxLaw.LimitsOnCharitableTransfers
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
deriving instance Repr,ToJson,FromJson for Deed

def recordedCorrection (x : Deed) := (effectiveDeed x).map California.Date.stamp

theorem only_eligible_original_date (x : Deed) (r : Option Nat) :
    some (recordedCorrection x)=some r ↔
      let timely := x.original.valid ∧ x.changed.valid ∧
        x.original.stamp ≤ x.changed.stamp ∧ x.changed.stamp ≤ 20230724 ∧
        x.noticeLanguageAndBothSignatures
      let excluded := x.reportableOr201710 ∨ x.h7Denied ∨
        x.contestedFederalDisallowanceDocketedBeforeChange ∨
        x.claimedCausedFinalUnderpaymentPenalty6662Or3
      Rules.Clauses timely excluded none (some x.original.stamp) none r := by
  simp [recordedCorrection,effectiveDeed,eligibleCorrection,Rules.Clauses]
  grind

def specialListing (ca : Bool) (p : California.Date × Bool) : Option (List String × Bool) :=
  if p.1.valid then some (limitations ca p.2 p.1,!ca) else none

theorem statute_of_limitations_only (ca : Bool) (p : California.Date × Bool)
    (v : List String × Bool) :
    specialListing ca p=some v ↔ p.1.valid ∧ (v.2=true ↔ ¬ca) ∧
      let barred := p.2 ∧ (if ca then 20240101 else 20221230) ≤ p.1.stamp
      (barred → v.1=if ca then ["CA:19755"] else ["US:6501/c/10","US:6235/c/6"]) ∧
      (¬barred → v.1=[]) := by
  rcases v with ⟨l,b⟩
  cases ca <;> simp [specialListing,limitations] <;> grind

/-- Failure to attach a historic statement under (f)(19) is distinct
    from disqualification under (h)(7). Age and family exceptions address (h)(7). -/
def meetsTier (ca : Bool) (p : Preservation) (t : Tier) : Prop :=
  2*t.contribution ≤ 5*t.relevantBasis.sum ∨
  (historic p.land ∧ t.historicReturnStatementAndInformation) ∨
  (¬historic p.land ∧ (aged t p.date ∨ family ca t))

theorem tests_at_each_tier (ca : Bool) (p : Preservation) (t : Tier) :
    Charity.admitted ca p.date (historic p.land) t ↔ meetsTier ca p t := by
  unfold Charity.admitted aboveMultiple meetsTier
  split <;> simp_all

def initialLand (ca : Bool) (p : Preservation) :=
  if validLand p then some (conservationAllowance ca p) else none

theorem amount_before_percentage (ca : Bool) (p : Preservation) (v : Nat) :
    initialLand ca p=some v ↔ validLand p ∧
       let feeOK := ca ∨ ¬p.land.districtExteriorRestriction ∨ p.claimed≤10000 ∨ p.paid500WithFederalReturn
       let allOK := qualifies p.land ∧ feeOK ∧ ∀ t∈p.tiers, meetsTier ca p t
       (allOK → v=netLand p) ∧ (¬allOK → v=0) := by
  have gates : permitted ca p ↔ qualifies p.land ∧
        (ca ∨ ¬p.land.districtExteriorRestriction ∨ p.claimed≤10000 ∨ p.paid500WithFederalReturn) ∧
        ∀ t∈p.tiers, meetsTier ca p t := by
    simp [permitted,needsFee,List.all_eq_true,tests_at_each_tier];grind
  simp only [←gates,initialLand,conservationAllowance]
  grind

theorem qualified_company_property (p : Land × Bool) (v : Bool) :
    some (corporateLand p)=some v ↔
       (v=true ↔ p.1.interest≠.other ∧ p.2 ∧ conservationPurpose p.1.purpose ∧
          p.1.protectedForeverExclusively ∧
          (p.1.retainedMineralAndSurfaceMiningPossible → p.1.separatedEstatesMiningNegligible) ∧
          (p.1.districtExteriorRestriction → p.1.entireExteriorAndNoInconsistentChange ∧
            p.1.perjuryAgreementDoneePurposeCapacityCommitment ∧ p.1.appraisalPhotosRestrictionsFiled)) := by
  obtain ⟨l,h⟩ := p
  cases h <;> cases v <;> simp [corporateLand,qualifies, Bool.or_eq_true, Bool.and_eq_true] <;> grind

def deedAt (day : Nat) : Deed := ⟨⟨2022,4,11⟩,⟨2023,7,day⟩,true,false,false,false,false⟩
def historicLand (paid : Bool) : Preservation :=
  let p := landSample true
  {p with
    paid500WithFederalReturn := paid
    land := {p.land with
      purpose := .historicBuilding true
      districtExteriorRestriction := true
      entireExteriorAndNoInconsistentChange := true
      perjuryAgreementDoneePurposeCapacityCommitment := true
      appraisalPhotosRestrictionsFiled := true}
    tiers := p.tiers.map fun t => {t with historicReturnStatementAndInformation := true}}
end TaxLaw.AnnualTaxLaw
