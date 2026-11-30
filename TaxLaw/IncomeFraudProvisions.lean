import TaxLaw.IncomeOffenseElements
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FalseIncomeDocument where
  declaration : Proceedings.Document
  conduct : OfferConduct
  requiredByIncomeOrCorporationLawOrRegulation : Bool
  simulatedOrFalseExecutionOrSignatureOrParticipation : Bool
  taxedGoodsOrPropertySubjectToIdentifiedLevy : Bool
  participationInRemovalDepositOrConcealment : Bool
  intendedDefeatOfCoveredAssessmentOrCollection : Bool
  settlementAgreementOrCompromiseSection : Option Nat
  offerDate : Option Date
  individualSignatureOnFiledDocument : Bool
  deriving Repr, ToJson, FromJson
def falseExecution (p : FalseIncomeDocument) :=
  p.requiredByIncomeOrCorporationLawOrRegulation && p.simulatedOrFalseExecutionOrSignatureOrParticipation
def assessmentConcealment (p : FalseIncomeDocument) :=
  p.taxedGoodsOrPropertySubjectToIdentifiedLevy && p.participationInRemovalDepositOrConcealment &&
    p.intendedDefeatOfCoveredAssessmentOrCollection
def misconductInOffer (p : FalseIncomeDocument) :=
  p.conduct.willful && p.conduct.relatesToOfferOrAgreement &&
    p.offerDate.all (fun d => d.valid && d.year ≥ 1999) &&
    p.settlementAgreementOrCompromiseSection.any [19441,19442,19443].contains &&
    (stateConcealment p.conduct || offerRecordAct p.conduct)
def incomeFelony (p : FalseIncomeDocument) :=
  p.conduct.person != .unrelated && (Proceedings.commonViolation p.declaration || falseExecution p ||
    assessmentConcealment p || misconductInOffer p)
def falseIncomeRows (src : String) (p : FalseIncomeDocument) : Plan Effect :=
  let d := p.declaration
  let c := p.conduct
  let offence := incomeFelony p
  let sentence := offence && c.conviction
  let offer := offence && misconductInOffer p
  let row := directRow
  ⟨src,[
    row offence "Felony on these elements." ++
      sanctionLimit sentence (Proceedings.limits false d).fineDollarsHere "Fine ceiling. Penal Code section 1170(h) imprisonment or both." ++
      prosecutionCosts sentence true ⟨c.conviction,c.investigationCents,c.prosecutionCents,false⟩,
    row (offence && Proceedings.signedPersonally d) "Willfully made and subscribed under penalty of perjury without belief in material truth.",
    row (offence && Proceedings.participated d) "Willful assistance or advice on fraudulent or materially false presentation. Principal's knowledge or consent is immaterial.",
    row (offence && falseExecution p) "False, simulated or fraudulent execution, signature or participation in execution.",
    row (offence && assessmentConcealment p) "Taxed goods or leviable property with intent to defeat covered assessment or collection.",
    row offer "Willful conduct in a section 19441, 19442 or 19443 matter or offer.",
    row (offer && stateConcealment c) "Concealment of estate property from state personnel.",
    row (offer && offerRecordAct c) "Covered record or statement misconduct relating to a liable person's estate or finances.",
    row (offence && d.corporation) "Corporate fine ceiling increased to $200,000.",
    row p.individualSignatureOnFiledDocument "A name signed to a filed document, including an electronic filing, is prima facie evidence of signature.",
    row (c.person != .unrelated) "Covered taxpayer, relative, agent, fiduciary, representative, corporation or ownership or control relation.",
    row (p.offerDate.any (fun t => t.valid && t.year ≥ 1999)) "Offer falls within the amended rules." ++
      [clause (p.offerDate.any (fun t => !t.valid || t.year < 1999)) False (.review "Determine applicable law for the offer date.")]]⟩
def incomeFelonyCase : FalseIncomeDocument :=
  ⟨⟨false,false,false,false,false,false,true⟩,
   ⟨.taxpayer,true,false,false,false,true,.falseStatement,false,true,true,100000,200000⟩,
   false,false,false,false,false,some 19442,some ⟨2025,1,1⟩,false⟩
theorem offer_felony_scope :
    let p := incomeFelonyCase
    incomeFelony p ∧ (Proceedings.limits false p.declaration).fineDollarsHere = 200000 ∧
    !incomeFelony {p with offerDate := some ⟨1998,12,31⟩} ∧
    !incomeFelony {p with conduct := {p.conduct with willful := false}} := by decide +kernel

inductive RefundConduct where
  | warrantUtterPassOrNegotiate | procureAnyForm | helpOrCounselEither | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure RefundWrongdoing where
  method : RefundConduct
  stateIssuedIncomeTaxRefundGeneratedByReturn : Bool
  knowsRecipientNotEntitled : Bool
  willful : Bool
  intentToDefraud : Bool
  individualsEndorsementOnStateRefundWarrant : Bool
  individual : Bool
  status : ProsecutionStatus
  deriving Repr, ToJson, FromJson
def refundViolation (aggravated : Bool) (p : RefundWrongdoing) :=
  p.stateIssuedIncomeTaxRefundGeneratedByReturn && p.knowsRecipientNotEntitled && p.method != .other &&
    (!aggravated || (p.willful && p.intentToDefraud))
def wrongfulRefundRows (src : String) (p : RefundWrongdoing) : Plan Effect :=
  let special := src == "19721"
  let offense := refundViolation special p
  let sentence := offense && p.status.conviction
  let row := directRow
  let grounds := [
    sanctionLimit offense (if special then 10000 else 5000) "Maximum penalty recoverable for the People.",
    row (offense && p.method == .warrantUtterPassOrNegotiate) "Covered handling of an unwarranted state refund warrant.",
    row (offense && p.method == .procureAnyForm) "Covered procurement of an unwarranted refund in any form.",
    row (offense && p.method == .helpOrCounselEither) "Covered assistance, encouragement or advice."]
  let signature := row p.individualsEndorsementOnStateRefundWarrant "Endorsed name is prima facie evidence of signature."
  let civil := civilPenaltyRecovery offense p.status
  let sentencing := if special then
    [sanctionLimit sentence 50000 "Maximum fine. County jail up to one year, state prison or fine and imprisonment at the court's discretion." ++
      prosecutionCosts sentence true p.status,signature,civil]
    else [signature,civil,yearMisdemeanor offense true 10000 p.status]
  ⟨src,grounds ++ sentencing ++ [row (sentence && p.individual) "Apply Penal Code section 502.01."]⟩
def refundWrongdoingCase : RefundWrongdoing :=
  ⟨.procureAnyForm,true,true,true,true,false,true,⟨true,3000,4000,true⟩⟩
theorem intentional_refund_requires_knowledge (p : RefundWrongdoing) (h : refundViolation true p) :
    refundViolation false p ∧ p.intentToDefraud ∧ p.knowsRecipientNotEntitled := by
  simp [refundViolation] at *
  grind
end TaxLaw.StateProcedureLaw
