import TaxLaw.StateRemedies
import TaxLaw.LateCredit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure Remedy ReleaseRefund

inductive EmploymentChange where
  | layoff | demotion | forcedNewClass | forcedMoveRequiringRelocation | timeBaseReduction
  | shifts | daysOff | sameClassAndGeneralLocation
  deriving Repr, ToJson, FromJson, DecidableEq

def countsAsDisplacement : EmploymentChange → Bool
  | .shifts | .daysOff | .sameClassAndGeneralLocation => false
  | _ => true

inductive FtbClaim where
  | implicitReturn (q : Claims) (credit19002OrEstimated19023_19024_19136ExcessCents : Nat)
  | negotiated (caArticle3Written irsAgreedOrRenewed : Bool)
    (executed claimOrAllowance ordinaryEnd lastAssessmentNotice : Date)
  | paidElsewhere (attributable18001Through18006 : Bool) (paid end19306 : Date)
  | contract (irsOrIncomeTaxState delinquentPart10_10_2_11 causesNetDisplacement : Bool)
  | employeeChange (c : EmploymentChange)
  deriving Repr, ToJson, FromJson

inductive FtbRight where
  | noImplicitClaim | claimShown (cents : Nat) | unfiledBarsWithholdingAndEstimateRefund
  | generalLimit (deadline : Date) | assessmentLimit (deadline : Date)
  | creditLimit (deadline : Date)
  | mayAgreeSetFeesAndReferInFTBName | noAgreementHere
  | countsTowardDisplacement (yes : Bool)
  deriving Repr, ToJson, DecidableEq

def ftbClaimRule (k : String) : ProcedureRule FtbClaim FtbRight
  | .implicitReturn q excess => do
    guard (k=="19307" && q.unextendedDue.valid && !q.returnFiled.any (fun d => !d.valid))
    return ⟨q.returnFiled.isSome,implicitClaim q excess,
      .unfiledBarsWithholdingAndEstimateRefund,.noImplicitClaim,.claimShown excess⟩
  | .negotiated ca us executed event ordinary limit => do
    guard ((k=="19308" || k=="19309") && [executed,event,ordinary,limit].all (·.valid))
    let agreed := us || (ca && executed.stamp≤ordinary.stamp)
    let x := Consent.mk agreed executed event ordinary limit
    return ⟨agreed,!consentControls x,.generalLimit ordinary,.assessmentLimit limit,.generalLimit ordinary⟩
  | .paidElsewhere eligible paid original => do
    guard (k=="19311.5" && paid.valid && original.valid)
    return .onlyWhen (eligible && paid.year≥2009) (.generalLimit original)
      (.creditLimit (laterDate original (months paid 12)))
  | .contract agency debt displacement => do
    guard (k=="19377.5")
    return ⟨agency && debt,displacement,.noAgreementHere,.mayAgreeSetFeesAndReferInFTBName,.noAgreementHere⟩
  | .employeeChange c => do
    guard (k=="19377.5")
    return .onlyWhen (countsAsDisplacement c) (.countsTowardDisplacement false) (.countsTowardDisplacement true)

def shownExcess (n : Nat) : FtbClaim :=
  .implicitReturn (originalClaims ⟨2030,4,15⟩ 0 0 0) n

theorem more_than_one_dollar :
  resolve (ftbClaimRule "19307") (shownExcess 100)=some .noImplicitClaim ∧
  resolve (ftbClaimRule "19307") (shownExcess 101)=some (.claimShown 101) :=
  by decide +kernel

def nearConsent (day : Nat) : FtbClaim :=
  .negotiated true false ⟨2029,1,8⟩ ⟨2029,1,day⟩ ⟨2030,4,15⟩ ⟨2031,7,1⟩

theorem before_consent_controls :
  resolve (ftbClaimRule "19309") (nearConsent 7)=some (.generalLimit ⟨2030,4,15⟩) ∧
  resolve (ftbClaimRule "19308") (nearConsent 8)=some (.assessmentLimit ⟨2031,7,1⟩) :=
  by decide +kernel

theorem transfers_and_shifts :
  resolve (ftbClaimRule "19377.5") (.contract true true (countsAsDisplacement .forcedNewClass))=
    some .noAgreementHere ∧
  resolve (ftbClaimRule "19377.5") (.contract true true (countsAsDisplacement .daysOff))=
    some .mayAgreeSetFeesAndReferInFTBName := by decide +kernel

theorem income_claim_and_interstate_effect (k : String) (x : FtbClaim) (v : FtbRight) :
    resolve (ftbClaimRule k) x=some v ↔ permits (ftbClaimRule k) x v :=
  prescribed_effect (ftbClaimRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
