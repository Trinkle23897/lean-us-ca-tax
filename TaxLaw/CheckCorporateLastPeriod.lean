import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def closingPath (x : CaliforniaYear) :=
  match sector x.industry with
  | .bank => Levy.bank
  | .corporation => if endingThisYear x then .dissolveOrdinary else .ordinary
  | .financial => if endingThisYear x then .dissolveFinancial else .financial

def OnEnding (x : CaliforniaYear) (q : Levy) :=
  (BusinessSector x.industry .bank ∧ q = .bank) ∨
  (BusinessSector x.industry .corporation ∧
    ((EndsThisYear x ∧ q = .dissolveOrdinary) ∨ (¬EndsThisYear x ∧ q = .ordinary))) ∨
  (BusinessSector x.industry .financial ∧
    ((EndsThisYear x ∧ q = .dissolveFinancial) ∨ (¬EndsThisYear x ∧ q = .financial)))

theorem last_measure (x : CaliforniaYear) (q : Levy) : closingPath x = q ↔ OnEnding x q := by
  simp only [OnEnding,←leasing_exception,←recorded_end]
  cases h : sector x.industry <;> simp [closingPath,h] <;> grind

def exitYear (finance : Bool) (x : CaliforniaYear) :=
  x.minimum.classification == .corporation && !shortDormant x.minimum.contact &&
    (!finance || sector x.industry == .financial) &&
    (endingThisYear x || x.lastCessation.any (fun c => x.minimum.contact.year.contains c.ceasedOn))

def LastPeriod (finance : Bool) (x : CaliforniaYear) :=
  (EndsThisYear x ∨ ∃ c, x.lastCessation = some c ∧ x.minimum.contact.year.contains c.ceasedOn) ∧
  (finance → BusinessSector x.industry .financial) ∧ ¬Dormant x.minimum.contact ∧
    x.minimum.classification = .corporation

theorem ceased_or_withdrew (f : Bool) (x : CaliforniaYear) : exitYear f x ↔ LastPeriod f x := by
  simp [exitYear,LastPeriod,any_witness,leasing_exception,recorded_end,←no_business_for_fifteen_days]
  grind

structure LastTax where
  cessationOrExitCharge : Option Charge
  minimumWaivedAfterFinalReturn : Bool
  deriving Repr, ToJson, DecidableEq

def finalAssessment (f : Bool) (x : CaliforniaYear) : Outcome LastTax :=
  requireFacts (taxRecords x) chapterGaps <|
  if exitYear f x then
    finding netGaps ((amount x (closingPath x)).map (fun c => ⟨some c,postFinal x.minimum⟩))
  else if !f && x.minimum.classification == .corporation && postFinal x.minimum then .special ⟨none,true⟩
  else .outside

def LastTaxDue (x : CaliforniaYear) (v : LastTax) :=
  (v.minimumWaivedAfterFinalReturn ↔ PostFinal x.minimum) ∧
  ∃ q c, v.cessationOrExitCharge = some c ∧ OnEnding x q ∧ TaxDue x q c

theorem exit_amount (x : CaliforniaYear) (v : LastTax) :
    (amount x (closingPath x)).map (fun c => LastTax.mk (some c) (postFinal x.minimum)) = some v ↔
    LastTaxDue x v := by
  cases v
  simp [Option.map_eq_some_iff,LastTaxDue,←last_measure,←charged_amount,←after_final]
  grind

def ContinuedWaiver (f : Bool) (x : CaliforniaYear) :=
  PostFinal x.minimum ∧ x.minimum.classification = .corporation ∧ ¬f

def TaxAtClosure (f : Bool) (x : CaliforniaYear) (y : Outcome LastTax) :=
  Supported (taxRecords x) chapterGaps
    ((LastPeriod f x ∧ Finding netGaps (LastTaxDue x) y) ∨
     (¬LastPeriod f x ∧
      ((ContinuedWaiver f x ∧ y = .special ⟨none,true⟩) ∨ (¬ContinuedWaiver f x ∧ y = .outside)))) y

theorem exit_or_later (f : Bool) (x : CaliforniaYear) (y : Outcome LastTax) :
    finalAssessment f x = y ↔ TaxAtClosure f x y := by
  apply supported Iff.rfl
  simp only [ContinuedWaiver,←after_final,←ceased_or_withdrew,←found (exit_amount x)]
  cases exitYear f x <;> simp <;> grind

def finalAssessmentRule := rule (TaxAtClosure false) (finalAssessment false) (exit_or_later false)
  (endedCalifornia nonfinancial)
def financialClosureRule := rule (TaxAtClosure true) (finalAssessment true) (exit_or_later true)
  (endedCalifornia financial)

structure FinalDesignation where
  filed18601 : Bool
  markedFinalAtPrescribedPlace : Bool
  becauseOfWithdrawalOrDissolution : Bool
  deriving Repr,ToJson,FromJson

structure EndingInformation where
  treatedAsRequest : Bool
  boardMustIdentifyAllRequiredDocumentsForBothOffices : Bool
  deriving Repr,ToJson,DecidableEq

def endingInformation (d : FinalDesignation) :=
  assess (d.filed18601 && d.markedFinalAtPrescribedPlace && d.becauseOfWithdrawalOrDissolution) false
    (EndingInformation.mk true true)

def DocumentDuty (d : FinalDesignation) :=
  Determination (d.becauseOfWithdrawalOrDissolution ∧ d.filed18601 ∧ d.markedFinalAtPrescribedPlace)
    False (fun v : EndingInformation => v.treatedAsRequest ∧ v.boardMustIdentifyAllRequiredDocumentsForBothOffices)

theorem designation_requests_forms (d : FinalDesignation) (y : Outcome EndingInformation) :
    endingInformation d = y ↔ DocumentDuty d y := by
  apply determines _ (by simp) _ y
  · simp
    grind
  · rintro ⟨a,b⟩
    simp [eq_comm]

def finalInformationRule := rule DocumentDuty endingInformation designation_requests_forms ⟨true,true,true⟩

/-- Under §23186 the 2025 rate is fixed by statute. The contingency of
  a taxpayer leaving before a rate to be set later does not arise. -/
structure DeterminedRate where
  enactedBasisPoints : Nat
  provisionalChargeAndDemand : Bool
  newRateRefundInThirtyDays : Bool
  deriving Repr,ToJson,DecidableEq

def departureRate (i : Industry) :=
  assess (sector i != .corporation) false (DeterminedRate.mk (bp i) false false)

def FixedByStatute (i : Industry) :=
  Determination (BusinessSector i .bank ∨ BusinessSector i .financial) False
    (fun v : DeterminedRate => Rate2025 i v.enactedBasisPoints ∧
      ¬v.provisionalChargeAndDemand ∧ ¬v.newRateRefundInThirtyDays)

theorem rates_already_determined (i : Industry) (y : Outcome DeterminedRate) :
    departureRate i = y ↔ FixedByStatute i y := by
  apply determines _ (by simp) _ y
  · simp only [←leasing_exception]
    cases sector i <;> simp
  · rintro ⟨a,b,c⟩
    simp [rate_schedule]

def certainBankRate := rule FixedByStatute departureRate rates_already_determined financial
end TaxLaw.CheckCorporate
