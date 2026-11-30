import TaxLaw.CollectionLitigation

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

structure CivilAction where
  stateEnforcingRightUnderPart : Bool
  broughtUnder : String
  courtOrderedMove : Bool
  attorneyGeneralConsents : Bool
  prosecutorConsents : Bool
  deriving Repr, ToJson, FromJson
def actingUnder (ref : String) (a : CivilAction) :=
  a.stateEnforcingRightUnderPart && (ref.isEmpty || ref == a.broughtUnder)
def venueChanged (onlyAttorneyGeneral : Bool) (a : CivilAction) :=
  a.courtOrderedMove && (if onlyAttorneyGeneral then a.attorneyGeneralConsents else a.prosecutorConsents)
def civilActionRows (src ref : String) (a : CivilAction) : Plan Effect :=
  let active := actingUnder ref a
  let trial := active && ["6962","38622","19412","19372"].contains src
  let prosecutor := active && !["6962","38622","19412"].contains src
  let ftb := (src == "19372" || src == "19412" || src == "19413")
  let newPlace := venueChanged (!ftb) a
  ⟨src,[[clause prosecutor False (.instruction (if ftb then "Attorney General or FTB counsel shall prosecute."
                           else "Attorney General shall prosecute.")),
    clause (prosecutor && src != "19372") False
      (.instruction "Apply the CCP provisions on service of summons, pleadings, proofs, trials and appeals."),
    clause trial newPlace (.instruction "Try the action in Sacramento County."),
    clause (trial && newPlace) False (.instruction "Authorized change in place of trial.")]]⟩
theorem venue_needs_order_and_consent :
    let a : CivilAction := ⟨true,"19371",true,false,true⟩
    venueChanged false a ∧ venueChanged true a = false ∧
    venueChanged false {a with courtOrderedMove := false} = false := by decide +kernel

structure UseProcess where
  actionUnderPart : Bool
  relatesToUseTax : Bool
  ordinaryCivilCodesProcedure : Bool
  retailerMaintainsCaliforniaBusiness : Bool
  servedInCalifornia : Bool
  agentOrClerkEmployedAtThatBusiness : Bool
  copySentForthwith : Bool
  registeredMail : Bool
  sentToRetailerPrincipalOrHomeOffice : Bool
  deriving Repr, ToJson, FromJson
def substituteService (q : UseProcess) :=
  q.retailerMaintainsCaliforniaBusiness && q.servedInCalifornia && q.agentOrClerkEmployedAtThatBusiness
def forwardCopy (q : UseProcess) :=
  q.copySentForthwith && q.registeredMail && q.sentToRetailerPrincipalOrHomeOffice
def useTaxServiceRows (src : String) (q : UseProcess) : Plan Effect :=
  let eligible := q.actionUnderPart && q.relatesToUseTax
  let alternate := eligible && substituteService q
  ⟨src,[[clause (eligible && q.ordinaryCivilCodesProcedure) False (.instruction "Civil Code and Code of Civil Procedure service permitted."),
    clause alternate False (.instruction "May use service on the retailer's in-state agent or clerk."),
    clause alternate (forwardCopy q) (.instruction "Immediately send a copy by registered mail to the retailer's principal or home office.")]]⟩

inductive AttachmentMethod where
  | exceptShowing | chapterFive | noBondOrAffidavit | noAffidavit | unspecified
  deriving Repr, DecidableEq
structure InterimSuit where
  action : CivilAction
  observedOtherChapterFiveProcedure : Bool
  made485010Showing : Bool
  certificateBy : Option Agency
  showsDelinquency : Bool
  supplierTaxDeterminedAndUnpaid : Bool
  -- Enter only delinquent items actually certified. Section 7865(a) also
  -- reaches costs, unlike §7865(b)'s certified supplier indebtedness.
  principalCents : Nat
  penaltyCents : Nat
  interestCents : Nat
  costsCents : Nat
  deriving Repr, ToJson, FromJson
def canAttach (method : AttachmentMethod) (q : InterimSuit) :=
  match method with
  | .exceptShowing => q.observedOtherChapterFiveProcedure
  | .chapterFive => q.observedOtherChapterFiveProcedure && q.made485010Showing
  | .noBondOrAffidavit | .noAffidavit => true
  | .unspecified => false
def attachmentText : AttachmentMethod → String
  | .exceptShowing => "Writ may issue under CCP §485.010 ff. without the showing required by §485.010."
  | .chapterFive => "Writ may issue in the manner provided by CCP §485.010 ff."
  | .noBondOrAffidavit => "Attachment may issue without a prior bond or affidavit."
  | .noAffidavit => "Attachment may issue without a prior affidavit."
  | .unspecified => ""
def certificateSum (src : String) (q : InterimSuit) :=
  let interest := if src == "50122" then 0 else q.interestCents
  let other := if ["38514","40144","41118","6714"].contains src then q.costsCents else 0
  q.principalCents + q.penaltyCents + interest + other
def certificateActor (src : String) :=
  if src == "19374" then Agency.franchiseBoard else if src == "41118" then .department else .board
def evidenceFor (src : String) :=
  if src == "11474" then "levy, default and compliance in property assessment, computation and levy"
  else if src == "19374" then "levy, penalties, interest, delinquency and compliance of FTB and the board under Parts 10, 10.2 and 11"
  else if ["30303","38514","40144","41118","6714"].contains src then
    "determination, delinquency as certified and procedural compliance in computation and determination"
  else "levy, delinquency as certified and procedural compliance in computation and levy"
def suitEvidenceRows (src ref : String) (method : AttachmentMethod) (certificate : Bool)
    (q : InterimSuit) : Plan Effect :=
  let active := actingUnder ref q.action
  let shown := if src == "7865" then q.supplierTaxDeterminedAndUnpaid else q.showsDelinquency
  let evidence := active && certificate && q.certificateBy == some (certificateActor src) && shown
  let amount := certificateSum src q
  let ordinary := [
    clause (active && canAttach method q) False (Effect.instruction (attachmentText method)),
    clause evidence False (.instruction ("Certificate is prima facie evidence of " ++ evidenceFor src ++ ".")),
    clause evidence False (.cents amount)]
  let fuel := [
    directRow evidence "Supplier certificate is prima facie evidence of the listed matters.",
    [clause evidence False (Effect.instruction "Determination, delinquency and amount due including costs."),
     clause evidence False (.cents (amount+q.costsCents))],
    [clause evidence False (.instruction "Supplier indebtedness for unpaid tax, interest and penalties."),
     clause evidence False (.cents amount)],
    directRow evidence "Full compliance of all responsible persons with the forms of determination and levy."]
  ⟨src,if src == "7865" then fuel else [ordinary]⟩
def interimCase (ref : String) : InterimSuit :=
  ⟨⟨true,ref,false,false,false⟩,true,false,some .board,true,false,500,20,70,80⟩
theorem showing_and_interest_restrictions :
    let q := interimCase "32351"
    canAttach .exceptShowing q ∧ canAttach .chapterFive q = false ∧
    certificateSum "50122" q = 520 ∧ certificateSum "32352" q = 590 ∧
    certificateSum "6714" q = 670 := by decide +kernel
end TaxLaw.StateProcedureLaw
