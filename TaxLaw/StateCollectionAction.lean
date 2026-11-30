import TaxLaw.CollectionLien
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, FromJson, ToJson for Suit, Claim, Release, Rank, LienDate, Attachment

structure StateAction where
  caseDates : Suit
  institutedByStateToCollect : Bool
  useTaxAction : Bool
  showsDelinquencyByCertificate : Bool
  otherwiseConformsCCPChapter5 : Bool
  ordinaryService : Bool
  inStateAgentOrClerkOfRetailerAtBusiness : Bool
  copyImmediatelyRegisteredToPrincipalOrHomeOffice : Bool
  deriving Repr, ToJson, FromJson

inductive JudicialPower where
  | unavailable
  | mayBringStateOtherStateOrFederal
  | attorneyGeneralProsecutesUnderCivilProcedure
  | mayIssueAttachmentWithout485010Showing
  | presumptiveProofOfTaxDefaultAndCompliance
  | properService
  | mustMailRegisteredCopy
  deriving Repr, ToJson, DecidableEq

def collectionProceeding (k : String) (q : StateAction) : Option (Resolution JudicialPower) := do
  let d := q.caseDates
  guard (d.suitDay.valid && d.due.valid && !d.delinquent.any (fun t => !t.valid))
  let eligible := canSue d
  let active := eligible && q.institutedByStateToCollect
  let action (subject : Bool) (effect : JudicialPower) := Resolution.onlyWhen subject .unavailable effect
  if k="6711" then return action eligible .mayBringStateOtherStateOrFederal
  if k="6712" then return action active .attorneyGeneralProsecutesUnderCivilProcedure
  if k="6713" then
    return action (active && q.otherwiseConformsCCPChapter5) .mayIssueAttachmentWithout485010Showing
  if k="6714" then
    return action (active && q.showsDelinquencyByCertificate) .presumptiveProofOfTaxDefaultAndCompliance
  guard (k=="6715")
  -- §6715 covers process in any action under this part relating to use tax.
  let substituted := q.inStateAgentOrClerkOfRetailerAtBusiness
  return ⟨q.useTaxAction && (q.ordinaryService || substituted),
          !q.ordinaryService && !q.copyImmediatelyRegisteredToPrincipalOrHomeOffice,
          .unavailable,.properService,.mustMailRegisteredCopy⟩

def stateCase (recorded : Bool) : StateAction :=
  ⟨⟨⟨2020,4,30⟩,none,recorded,⟨2025,4,30⟩⟩,true,true,true,true,false,true,false⟩

theorem effective_lien_preserves_collection :
  resolve (collectionProceeding "6711") (stateCase false)=some .unavailable ∧
  resolve (collectionProceeding "6711") (stateCase true)=some .mayBringStateOtherStateOrFederal ∧
  resolve (collectionProceeding "6715") (stateCase true)=some .mustMailRegisteredCopy := by decide +kernel

theorem state_lawsuit (k : String) (x : StateAction) (v : JudicialPower) :
    resolve (collectionProceeding k) x=some v ↔ permits (collectionProceeding k) x v :=
  prescribed_effect (collectionProceeding k) x v
end TaxLaw.ReturnsAndCollectionLaw
