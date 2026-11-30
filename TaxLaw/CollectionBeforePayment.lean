import TaxLaw.RightsRestoredByCertificate
namespace TaxLaw.CompanyGroupLaw
open Lean
inductive FinancialAssurance where
   | assumeLiability (terms : String) | bond (amount : Nat) | deposit (amount : Nat) | other (amount : Nat)
   deriving Repr,ToJson,FromJson,DecidableEq

structure Assurance where
  petitionForRevivorOrContractRelief : Bool
  requested : FinancialAssurance
  furnishedAndAccepted : Bool
  otherPrerequisites : Bool
  deriving Repr,ToJson,FromJson

structure SecurityTerms where
   mustNotify : Option FinancialAssurance
   mustIssueCertificate : Bool
   allowReturnsReasonablyAfterGrant : Bool
   constitutesAdmission : Bool
   releasesLiability : Bool
   deriving Repr,ToJson,DecidableEq

def treatmentOfBond (x : Assurance) : SecurityTerms :=
  let ready := x.petitionForRevivorOrContractRelief && x.furnishedAndAccepted
  ⟨if x.petitionForRevivorOrContractRelief then some x.requested else none,
     ready && x.otherPrerequisites,ready,false,false⟩

theorem deferred_filing_without_release (x : Assurance) (v : SecurityTerms) :
   some (treatmentOfBond x)=some v ↔
   v.mustNotify=(if x.petitionForRevivorOrContractRelief then some x.requested else none) ∧
   (v.allowReturnsReasonablyAfterGrant ↔ x.petitionForRevivorOrContractRelief ∧ x.furnishedAndAccepted) ∧
   (v.mustIssueCertificate ↔ v.allowReturnsReasonablyAfterGrant ∧ x.otherPrerequisites) ∧
    ¬v.constitutesAdmission ∧ ¬v.releasesLiability := by
  obtain ⟨s,a,b,c,d⟩ := v
  simp only [treatmentOfBond,Option.some.injEq,SecurityTerms.mk.injEq]
  rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b)];simp;grind

structure Prospects where
   determinedImprovesFullCollection : Bool
   afterRevivorUnderThisSection : Bool
   determinedNotImproved : Bool
   deriving Repr,ToJson,FromJson

/-- Authority to revive without full payment (the board may
    restrict time, function or both); authority to suspend again. -/
def revivalForCollection (x : Prospects) :=
   (x.determinedImprovesFullCollection,x.afterRevivorUnderThisSection && x.determinedNotImproved)

theorem recovery_discretion (x : Prospects) (v : Bool × Bool) :
    some (revivalForCollection x)=some v ↔ v.1=x.determinedImprovesFullCollection ∧
    (v.2 ↔ x.afterRevivorUnderThisSection ∧ x.determinedNotImproved) := by
   obtain ⟨a,b⟩ := v
   simp only [revivalForCollection,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=b)];simp;grind

structure EvidenceOfDefault where
    ftbCertificate : Bool
    statesNotificationOfDebt : Bool
    statesNonpayment : Bool
    statesNotificationOfReturnDuty : Bool
    statesNoFiling : Bool
    deriving Repr,ToJson,FromJson

def certifiedFacts (x : EvidenceOfDefault) :=
   (x.ftbCertificate && x.statesNotificationOfDebt && x.statesNonpayment,
    x.ftbCertificate && x.statesNotificationOfReturnDuty && x.statesNoFiling)

theorem two_prima_facie_routes (x : EvidenceOfDefault) (v : Bool × Bool) :
   some (certifiedFacts x)=some v ↔
    (v.1 ↔ x.ftbCertificate ∧ x.statesNotificationOfDebt ∧ x.statesNonpayment) ∧
    (v.2 ↔ x.ftbCertificate ∧ x.statesNotificationOfReturnDuty ∧ x.statesNoFiling) := by
   obtain ⟨a,b⟩ := v
   simp only [certifiedFacts,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b)];simp [and_assoc];grind

/-- Issuance is discretionary. Quote the reasonable cost of the
    verification and route fees actually received under §19604. -/
def statusLetter (costAndReceipts : Nat × Nat) :=
  (costAndReceipts.1,if costAndReceipts.2=0 then none else some (19604,costAndReceipts.2))

theorem good_standing_fee (x : Nat × Nat) (v : Nat × Option (Nat × Nat)) :
   some (statusLetter x)=some v ↔ v.1=x.1 ∧
    ((0<x.2 ∧ v.2=some (19604,x.2)) ∨ (x.2=0 ∧ v.2=none)) := by
   cases v; simp [statusLetter];grind
end TaxLaw.CompanyGroupLaw
