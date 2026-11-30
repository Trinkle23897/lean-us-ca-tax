import TaxLaw.RegulatingMachineReadableFiling
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
structure SignatureRule where
  documentRequired : Bool
  special6062or6063 : Bool
  electronicProceduresInPlace : Bool
  secretaryWaivedForClass : Bool
  alternateMethodAdoptedForClass : Bool
  filedAndExecutedUnderAlternateMethod : Bool
  disclosure6103cOrPowerOfAttorney : Bool
  practitionerGoodStandingRegulated31usc330 : Bool
  deriving Repr, ToJson, FromJson

inductive CorporateSigner where
 | president | vicePresident | treasurer | assistantTreasurer
 | chiefAccountingOfficer | dulyAuthorizedOtherOfficer | requiredFiduciary | other
 deriving DecidableEq, Repr, ToJson, FromJson

def officerSuffices (fiduciary6012b3 : Bool) (actor : CorporateSigner) :=
  if fiduciary6012b3 then actor == .requiredFiduciary
  else actor  !=  .other && actor  !=  .requiredFiduciary

theorem supersedes_officer (p : CorporateSigner) :
  officerSuffices true p ↔ p = .requiredFiduciary := by simp [officerSuffices]

inductive CADeclarant where
 | individual | estateTrustOrCorporation | partnership | llcClassifiedAsPartnership
 deriving DecidableEq, Repr, ToJson, FromJson

def signsUnder : CADeclarant → String
 | .individual => "18621"
 | .estateTrustOrCorporation => "18505(a)"
 | .partnership => "18633(a)"
 | .llcClassifiedAsPartnership => "18633.5"

inductive OriginalFormat where
 | eFiled | traditional | imaging
 deriving DecidableEq, Repr, ToJson, FromJson

structure ElectronicallySigned where
  taxSubject : CADeclarant
  requiredDocument : Bool
  otherwiseMustSign : Bool
  format : OriginalFormat
  prescribedForm : Bool
  filingDeclarationSignedUnderCorrectRule : Bool
  capturedInImmutableSystem : Bool
  ftbReproducedOnPaper : Bool
  retentionOrdered : Bool
  productionRequested : Bool
  deriving Repr, ToJson, FromJson

def validElectronic (x : ElectronicallySigned) :=
    x.format == .eFiled && x.prescribedForm &&
      (!x.requiredDocument || x.filingDeclarationSignedUnderCorrectRule)

def californiaSignature (x : ElectronicallySigned) : Plan MediaEffect :=
  let required := x.requiredDocument && x.format == .eFiled
  ⟨"18621.5",[
    [clause required False (.declarationUnder (signsUnder x.taxSubject)),
     media required (validElectronic x) "Submission incomplete. Treat as unfiled.",
     media required false "FTB may prescribe forms and retention instructions and request the declaration.",
     media (required && x.retentionOrdered) false "Preparer or taxpayer must keep electronic filing declaration.",
     media (required && x.productionRequested) false "Furnish declaration to FTB."],
    [media (x.otherwiseMustSign && x.format == .traditional && x.capturedInImmutableSystem &&
        x.ftbReproducedOnPaper) false "FTB reproduction is a valid original."],
    [media (x.otherwiseMustSign && validElectronic x) false "Deem signed, valid original including paper reproduction."],
    [media x.capturedInImmutableSystem false "Qualifying immutable electronic imaging system."],
    [media (x.requiredDocument && x.format  !=  .imaging) false "Traditional-medium definition covers non-imaging forms."],
    [media true false "Electronic includes modem, magnetic media, optical disk, fax or telephone."]]⟩

theorem no_signature_is_unfiled (x : ElectronicallySigned) (due : x.requiredDocument)
    (digital : x.format = .eFiled) (missing : ¬x.filingDeclarationSignedUnderCorrectRule) :
    claimAt (decidePlan (californiaSignature x)) 0 1 =
        some (.enacted (.instruction "Submission incomplete. Treat as unfiled.")) := by
  simp [californiaSignature,media,decidePlan,claimAt,judge,clause,validElectronic,due,digital,missing]

inductive Signing where
 | signingOptions (rule : SignatureRule)
 | corporateSigner (corporateIncome6012b3 signedName : Bool) (byWhom : CorporateSigner)
 | partnershipSigner (partnershipReturn6031 : Bool) (partnersSigned : Nat)
 | nameOnDocument (present : Bool)
 | verification6065 (required exemptedBySecretary : Bool)
 | verifiedState (required ftbOrElectronicException : Bool)
 | electronicState (signedForm : ElectronicallySigned)
 | compulsoryDisclosure (proprietarySoftwareOrElectronicForm requiresConsent17530_5ForAccess : Bool)
 | electronicUnderChapter9 (under18621_5 : Bool)
 deriving Repr, ToJson, FromJson

def signatures : Signing → Plan MediaEffect
 | .signingOptions x =>
   let interim := !x.electronicProceduresInPlace
   let changed := x.secretaryWaivedForClass || x.alternateMethodAdoptedForClass
   ⟨"US:6061",[
     [media x.documentRequired (x.special6062or6063 || x.secretaryWaivedForClass) "Sign under prescribed forms or regulations."],
     [media true false "Secretary must develop electronic signature procedures."],
     [media interim false "May waive signature for class while developing procedures."],
     [media interim false "May provide alternative signing methods for class while developing procedures."],
     [media changed false "Applies to specified class of documents required or permitted by tax law."],
     [media (x.alternateMethodAdoptedForClass && x.filedAndExecutedUnderAlternateMethod) false
       "Full civil and criminal effect of a signature, including perjury."],
     [media changed false "Secretary shall publish appropriate guidance for waiver or method."],
     [media (x.disclosure6103cOrPowerOfAttorney && x.practitionerGoodStandingRegulated31usc330) false
       "Uniform guidance for electronic taxpayer signatures required within six months of enactment."],
     [media x.practitionerGoodStandingRegulated31usc330 false "Covered practitioner under 31 USC §330."]]⟩
 | .corporateSigner fiduciary signed actor => ⟨"US:6062",[[
     media true fiduciary "Listed or duly authorized officer must sign.",
     media fiduciary false "§6012(b)(3) fiduciary must sign.",
     media (signed && officerSuffices fiduciary actor) false "Proper corporate signer.",
     media signed false "Prima facie evidence of authority to sign for the company."]]⟩
 | .partnershipSigner covered count => ⟨"US:6063",[[
     media covered false "Any one partner must sign.",
     media (covered && count>0) false "Partner signature and prima facie evidence of authority."]]⟩
 | .nameOnDocument signed => sentence "US:6064"
     (media signed false "Individual's signed name is prima facie evidence for all purposes of actual signature.")
 | .verification6065 due except => sentence "US:6065"
     (media due except "Written declaration under penalties of perjury required.")
 | .verifiedState due excused => ⟨"18621",[[
     media due excused "Declaration under penalties of perjury for prescribed Parts 10, 10.2 and 11 documents.",
     media due false "Use prescribed form or medium, file with FTB even if a blank form was never received.",
     media true false "FTB must prepare and distribute forms statewide and furnish on application."]]⟩
 | .electronicState x => californiaSignature x
 | .compulsoryDisclosure software demands => sentence "18621.7" (media (software && demands) false
     "FTB must refuse e-file approval for access conditioned on this disclosure consent.")
 | .electronicUnderChapter9 online => sentence "18626" (media online false "Included in 'return' for Chapter 9 criminal penalties.")

def signerCA (signature : Bool) : ElectronicallySigned :=
   ⟨.llcClassifiedAsPartnership,true,true,.eFiled,true,signature,false,false,true,false⟩

abbrev SigningOutcome := Judgments MediaEffect
abbrev signatureRulesRule := readPlan signatures

theorem signatureRules_cases (k : String) (x : Signing) (v : SigningOutcome) :
    resolve (signatureRulesRule k) x=some v ↔ permits (signatureRulesRule k) x v :=
  prescribed_effect (signatureRulesRule k) x v
end TaxLaw.CodeConstructionLaw
