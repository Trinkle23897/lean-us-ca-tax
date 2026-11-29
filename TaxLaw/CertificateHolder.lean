import TaxLaw.StateGiftIncrease
import TaxLaw.SpecialSales
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Appointee Authority Replacement1043 ExitSale)
deriving instance ToJson,FromJson,Repr for Appointee,Authority,Replacement1043,ExitSale
inductive PublicOffice where
 | executiveOfficerOrEmployee
 | usChiefOrAssociateJustice | circuitOrFederalCircuit | districtIncludingTerritories
 | internationalTrade | taxCourt | federalClaims | appealsVeteransClaims | appealsArmedForces
 | otherCongressionalCourt (goodBehaviorTenure : Bool)
 | other
 deriving DecidableEq,Repr,FromJson,ToJson
inductive Connected where
 | self | spouse (ownershipAttributed : Bool) | child (minor dependent ownershipAttributed : Bool)
 deriving FromJson,ToJson,Repr
structure CertificateHolder where
 office : PublicOffice
 special202 : Bool
 person : Connected
 trusteeForTrustProperty : Bool
 incomeOrPrincipalInterest : Bool
 trustInterestAlsoAttributed : Bool
 writtenIdentifiesProperty : Bool
 conflictReasonablyNecessaryOrCongressionalCommitteeCondition : Bool
 issuedBy : Authority
 deriving FromJson,ToJson,Repr
def entitledRelative : Connected → Bool
 | .self=>true | .spouse b=>b | .child m d a=>a && (m || d)
def positionOf (p : PublicOffice) : Appointee :=
 if p==.executiveOfficerOrEmployee then .executive
 else if p==.other || p==.otherCongressionalCourt false then .specialOrOther
 else .judicialSectionB6
def eligibleName (p : CertificateHolder) :=
 !p.special202 && entitledRelative p.person &&
  (!p.trusteeForTrustProperty || (p.incomeOrPrincipalInterest &&
      (match p.person with | .self=>true | _=>p.trustInterestAlsoAttributed)))
def issuerAndProperty (p : CertificateHolder) :=
 eligibleName p && p.writtenIdentifiesProperty && p.conflictReasonablyNecessaryOrCongressionalCommitteeCondition &&
   ((positionOf p.office==.executive && p.issuedBy==.presidentOrOGE) ||
    (positionOf p.office==.judicialSectionB6 && p.issuedBy==.judicialConferenceOrDesignee))
def Eligible1043 (p : CertificateHolder) :=
 (match p.person with | .self=>True | .spouse a=>a=true | .child m d a=> (m ∨ d) ∧ a=true) ∧
 (p.trusteeForTrustProperty → p.incomeOrPrincipalInterest ∧ (p.person=.self ∨ p.trustInterestAlsoAttributed)) ∧
 ¬p.special202 ∧ p.writtenIdentifiesProperty ∧ p.conflictReasonablyNecessaryOrCongressionalCommitteeCondition ∧
 p.office≠.other ∧ p.office≠.otherCongressionalCourt false ∧
 (p.issuedBy=if p.office=.executiveOfficerOrEmployee then .presidentOrOGE else .judicialConferenceOrDesignee)
theorem match_certificate (p : CertificateHolder) (v : Bool) :
 some (issuerAndProperty p)=some v ↔ (v=true ↔ Eligible1043 p) := by
 rw [yes_no]; cases w:p.person <;>simp [issuerAndProperty,eligibleName,entitledRelative,positionOf,Eligible1043,w] <;>grind
def taxJudge : CertificateHolder :=
 ⟨.taxCourt,false,.child false true true,true,true,true,true,true,.judicialConferenceOrDesignee⟩
end TaxLaw.ReplacementLaw
