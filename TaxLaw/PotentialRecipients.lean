import TaxLaw.SingleTrustBeneficiary
namespace TaxLaw.SubSLaw
open Lean
inductive RecipientType where
 | individual | estate | charity170c2through5 | public170c1 | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure Recipient where
 nameID : Nat
 kind : RecipientType
 contingent : Bool
 rightOrDiscretionIgnoringUnexercisedPowers : Bool
 firstMetDuringFinalYearBeforeFullSale : Bool
 nonresidentAlien : Bool
 deriving Repr,ToJson,FromJson
def potential (sold : Bool) (x : Recipient) :=
 x.rightOrDiscretionIgnoringUnexercisedPowers && !(sold && x.firstMetDuringFinalYearBeforeFullSale)
def eligibleRecipient (sold : Bool) (x : Recipient) :=
 x.kind != .other && (x.kind != .public170c1 || (x.contingent && !potential sold x))
theorem power_and_interest (sold : Bool) (x : Recipient) :
 eligibleRecipient sold x=true ↔
 x.kind=.individual ∨ x.kind=.estate ∨ x.kind=.charity170c2through5 ∨
 (x.kind=.public170c1 ∧ x.contingent ∧
    (¬x.rightOrDiscretionIgnoringUnexercisedPowers ∨ (sold ∧ x.firstMetDuringFinalYearBeforeFullSale))) := by
 cases k:x.kind <;>simp [eligibleRecipient,potential,k]
structure MultipleTrust where
 domestic : Bool
 persons : List Recipient
 disposedOfAllInIssuer : Bool
 purchasedBasis1012 : Bool
 electedQSSTForAnyCompany : Bool
 charitableRemainder664d : Bool
 exemptFederal : Bool
 exemptPart10Or11 : Bool
 trusteeUSElectionStart : Option Nat
 yearStart : Nat
 revokedByIRSConsent : Bool
 revokedByFTBConsent : Bool
 deriving Repr,ToJson,FromJson
def trustee (ca : Bool) (x : MultipleTrust) :=
 x.trusteeUSElectionStart.any (· ≤x.yearStart) &&
 !(if ca then x.revokedByFTBConsent else x.revokedByIRSConsent)
def esbtEligible (ca : Bool) (x : MultipleTrust) :=
 x.domestic && trustee ca x && !x.purchasedBasis1012 && !x.electedQSSTForAnyCompany &&
 !x.charitableRemainder664d && !(if ca then x.exemptPart10Or11 else x.exemptFederal) &&
 x.persons.all (eligibleRecipient x.disposedOfAllInIssuer)
def individuals (x : MultipleTrust) :=
 ((x.persons.filter (potential x.disposedOfAllInIssuer)).map Recipient.nameID).eraseDups
structure TestedTrust where
 eligible : Bool
 countTrustItself : Bool
 holdersBeforeGrouping : List Nat
 currentBeneficiaryRuleForAlienTest : Bool
 mustCheck641c : Bool
 deriving Repr,DecidableEq,ToJson
def esbt (ca : Bool) (x : MultipleTrust) : TestedTrust :=
 let ok:=esbtEligible ca x
 let l:=if ok then individuals x else []
 ⟨ok,ok && l.isEmpty,l,false,ok⟩
theorem recipient_is_not_alien_test (ca : Bool) (x : MultipleTrust) (v : TestedTrust) :
 some (esbt ca x)=some v ↔
 (v.eligible=true ↔ x.domestic ∧ trustee ca x ∧ ¬x.purchasedBasis1012 ∧
    ¬x.electedQSSTForAnyCompany ∧ ¬x.charitableRemainder664d ∧
    (if ca then ¬x.exemptPart10Or11 else ¬x.exemptFederal) ∧
    ∀ b∈x.persons,eligibleRecipient x.disposedOfAllInIssuer b) ∧
 v.holdersBeforeGrouping=(if v.eligible then individuals x else []) ∧
 (v.countTrustItself=true ↔ v.eligible ∧ v.holdersBeforeGrouping=[]) ∧
 ¬v.currentBeneficiaryRuleForAlienTest ∧ v.mustCheck641c=v.eligible := by
 have b : esbtEligible ca x=true ↔ x.domestic ∧ trustee ca x ∧ ¬x.purchasedBasis1012 ∧
    ¬x.electedQSSTForAnyCompany ∧ ¬x.charitableRemainder664d ∧
    (if ca then ¬x.exemptPart10Or11 else ¬x.exemptFederal) ∧
    ∀ b∈x.persons,eligibleRecipient x.disposedOfAllInIssuer b:=by cases ca <;>simp [esbtEligible,and_assoc]
 rw [←b]
 rcases v with ⟨e,c,l,a,m⟩
 cases y:esbtEligible ca x <;>cases e <;>simp [esbt,y] <;>grind
def contingent (sold : Bool) : MultipleTrust :=
 ⟨true,[⟨4,.public170c1,true,true,true,false⟩,⟨9,.individual,false,true,false,true⟩],
      sold,false,false,false,false,false,some 20210101,20250101,false,false⟩
end TaxLaw.SubSLaw
