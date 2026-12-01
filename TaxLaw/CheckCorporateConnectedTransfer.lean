import TaxLaw.CheckCorporateTransport

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck Transport

structure KinTransfer where
  record : Related
  registeredDomesticPartners : Bool
  satisfactoryRelationshipEvidence : Bool
  deriving Repr, ToJson, FromJson

def Kinship : Relation → Prop
  | .parent | .grandparent | .spouse | .child | .grandchild => True
  | .siblings link one other => other ≤ 17 ∧ one ≤ 17 ∧ link
  | .other => False

theorem linked_minor_siblings (r : Relation) : relative r ↔ Kinship r := by
  cases r <;> simp [relative,Kinship]
  grind

def familyRelief (x : KinTransfer) :=
  listed x.record.sale.asset && !x.record.sale.sellerInBusinessOfThisKind &&
    (x.registeredDomesticPartners || relative x.record.family)

def FamilyExemption (x : KinTransfer) :=
  listed x.record.sale.asset ∧
    (Kinship x.record.family ∨ x.registeredDomesticPartners) ∧ ¬x.record.sale.sellerInBusinessOfThisKind

def TrustExemption (x : KinTransfer) :=
  listed x.record.sale.asset ∧ ∃ t, x.record.trust = some t ∧
    t.unrestrictedSellerRevocation ∧ t.beneficialOwnershipUnchanged ∧
    t.wholeReversion ∧ t.solePriceAssumesExistingLoan ∧ t.transferredItemSoleCollateral

def transferredToTrust (x : KinTransfer) := listed x.record.sale.asset && x.record.trust.any toTrust

def familyGap := "Satisfactory evidence of relationship or registered domestic partnership"

def connectedSale (x : KinTransfer) :=
  requireFacts (!familyRelief x || x.satisfactoryRelationshipEvidence || transferredToTrust x) familyGap
    (exception (familyRelief x || transferredToTrust x))

def KinOrTrust (x : KinTransfer) (y : Outcome Bool) :=
  Supported ((FamilyExemption x ∧ ¬TrustExemption x) → x.satisfactoryRelationshipEvidence) familyGap
    (Exception (TrustExemption x ∨ FamilyExemption x) y) y

theorem trust_independent_of_family_and_business (x : KinTransfer) (y : Outcome Bool) :
    connectedSale x = y ↔ KinOrTrust x y := by
  have rel : familyRelief x ↔ FamilyExemption x := by
    simp [familyRelief,FamilyExemption,linked_minor_siblings]
    grind
  have tr : transferredToTrust x ↔ TrustExemption x := by
    cases h : x.record.trust <;> simp [transferredToTrust,TrustExemption,toTrust,h,and_assoc]
  apply supported
  · simp [←rel,←tr]
    grind
  · apply exceptions
    simp [rel,tr,or_comm]

def domesticSale : KinTransfer := ⟨⟨RetailTransactionsLaw.privateVehicle,.other,none⟩,true,true⟩

def familyAndTrust := rule KinOrTrust connectedSale trust_independent_of_family_and_business domesticSale

theorem authorized_in_either_capacity :
    connectedSale domesticSale = .special true ∧
    connectedSale {domesticSale with satisfactoryRelationshipEvidence := false} = .needs familyGap ∧
    connectedSale ⟨RetailTransactionsLaw.trustTransfer false,false,false⟩ = .special true ∧
    connectedSale ⟨RetailTransactionsLaw.trustTransfer true,false,true⟩ = .ordinary false := by
  decide +kernel

end TaxLaw.CheckCorporate
