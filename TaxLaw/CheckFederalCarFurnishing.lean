import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalCarFurnishing
open Lean StatutoryCheck

open CheckFederalEnergyCosts (Money cash)
open California (Date)

-- Evidence about completeness is field-specific. No names, account
-- numbers, actual TINs or VINs are requested.
structure Fields where
  payorNameAddressTinCorrect : Bool
  recipientNameAddressTinCorrect : Bool
  annualInterestCentsNumerator : Nat
  annualInterestDenominator : Nat
  openingPrincipalCorrect : Bool
  originationAndAcquisitionCorrect : Bool
  vehicleYearMakeModelVinCorrect : Bool
  additionalSecretaryItemsCorrect : Bool
  deriving Repr, ToJson, FromJson

def amountMatches (num den : Nat) (due : Rat) := den > 0 && (num : Rat) / (den : Rat) == due

def Fields.complete (f : Fields) (due : Rat) :=
  f.payorNameAddressTinCorrect && f.recipientNameAddressTinCorrect &&
    amountMatches f.annualInterestCentsNumerator f.annualInterestDenominator due &&
    f.openingPrincipalCorrect && f.originationAndAcquisitionCorrect &&
    f.vehicleYearMakeModelVinCorrect && f.additionalSecretaryItemsCorrect

structure InformationReturn where
  filed : Date
  electronic : Bool
  paperForm1096 : Bool
  prescribedOrCompliantSubstituteAtDesignatedOffice : Bool
  fields : Fields
  deriving Repr, ToJson, FromJson

structure Written where
  furnished : Date
  deliveredCompliantlyOrMailedToLastAddress : Bool
  contactNameAddressPhoneCorrect : Bool
  legendsAboutFilingPenaltyAndDeductionLimits : Bool
  fields : Fields
  deriving Repr, ToJson, FromJson

structure AccessibleTotal where
  madeAvailable : Date
  easilyAccessibleOnlineStatementOrEquivalent : Bool
  centsNumerator : Nat
  denominator : Nat
  deriving Repr, ToJson, FromJson

structure Performance where
  -- Include any separately authorized extended or postponed date.
  payorPostponement : Option Date
  irsPostponement : Option Date
  electronicRequired : Bool
  ordinaryReturn : Option InformationReturn
  written : Option Written
  noticeTotal : Option AccessibleTotal
  proven6724aReturnCause : Bool
  proven6724aStatementCause : Bool
  willfulNeglectReturn : Bool
  willfulNeglectStatement : Bool
  deriving Repr, ToJson, FromJson

-- January 31 and February 28 of 2026 are both Saturdays (§7503).
def deadline (ordinary : Nat) (ext : Option Date) :=
  max ordinary ((ext.map Date.stamp).getD 0)

def onTime (date : Date) (lastDay : Nat) :=
  date.valid && date.stamp ≤ lastDay && 20250101 ≤ date.stamp

def payorDue (p : Performance) := deadline 20260202 p.payorPostponement

def irsDue (p : Performance) (electronic : Bool) :=
  deadline (if electronic then 20260331 else 20260302) p.irsPostponement

def filed (p : Performance) (a : Rat) :=
  p.ordinaryReturn.any fun r => onTime r.filed (irsDue p r.electronic) &&
    (r.electronic || (!p.electronicRequired && r.paperForm1096)) &&
    r.prescribedOrCompliantSubstituteAtDesignatedOffice && r.fields.complete a

def furnished (p : Performance) (a : Rat) :=
  p.written.any fun w => onTime w.furnished (payorDue p) &&
    w.deliveredCompliantlyOrMailedToLastAddress && w.contactNameAddressPhoneCorrect &&
    w.legendsAboutFilingPenaltyAndDeductionLimits && w.fields.complete a

def available (p : Performance) (a : Rat) :=
  (p.noticeTotal.any fun t => onTime t.madeAvailable (payorDue p) &&
    t.easilyAccessibleOnlineStatementOrEquivalent && amountMatches t.centsNumerator t.denominator a) ||
  (p.written.any fun w => onTime w.furnished (payorDue p) &&
    w.deliveredCompliantlyOrMailedToLastAddress &&
    amountMatches w.fields.annualInterestCentsNumerator w.fields.annualInterestDenominator a)

inductive Treatment where
  | satisfiedNormally | satisfiedNotice202557 | outstandingWaiver6724a | outstandingConsiderPenalty
  deriving Repr, DecidableEq, ToJson

def treatment (transitional compliant cause neglect : Bool) : Treatment :=
  if compliant then .satisfiedNormally
  else if transitional then .satisfiedNotice202557
  else if cause && !neglect then .outstandingWaiver6724a
  else .outstandingConsiderPenalty

def rule6724 (transition done cause neglect : Bool) (y : Treatment) : Prop :=
  (done = false ∧ transition ∧ y = .satisfiedNotice202557) ∨
  (done ∧ y = .satisfiedNormally) ∨
  (transition = false ∧ done = false ∧
    ((cause ∧ neglect = false ∧ y = .outstandingWaiver6724a) ∨
    ((cause = false ∨ neglect) ∧ y = .outstandingConsiderPenalty)))

theorem relief_is_separate (t s c n : Bool) (v : Treatment) :
    treatment t s c n = v ↔ rule6724 t s c n v := by
  unfold treatment rule6724
  grind

structure Determination where
  requiredBy600Threshold : Bool
  interest : Money
  statementDeadline : Nat
  irsDeadlineIfFormal : Nat
  informationReturnAnd6721 : Treatment
  payorStatementAnd6722 : Treatment
  deriving Repr, DecidableEq, ToJson

def returnDue (p : Performance) :=
  irsDue p (p.electronicRequired || p.ordinaryReturn.any InformationReturn.electronic)

def status (p : Performance) (a : Rat) : Determination :=
  let t := available p a
  ⟨decide (60000 ≤ a),cash a,payorDue p,returnDue p,
    treatment t (filed p a) p.proven6724aReturnCause p.willfulNeglectReturn,
    treatment t (furnished p a) p.proven6724aStatementCause p.willfulNeglectStatement⟩

def compliance (p : Performance) (a : Rat) (v : Determination) : Prop :=
  (v.requiredBy600Threshold ↔ 60000 ≤ a) ∧ v.interest = cash a ∧
  v.statementDeadline = payorDue p ∧ v.irsDeadlineIfFormal = returnDue p ∧
  rule6724 (available p a) (filed p a) p.proven6724aReturnCause p.willfulNeglectReturn
    v.informationReturnAnd6721 ∧
  rule6724 (available p a) (furnished p a) p.proven6724aStatementCause p.willfulNeglectStatement
    v.payorStatementAnd6722

theorem effect_of_performance (p : Performance) (a : Rat) (v : Determination) :
    status p a = v ↔ compliance p a v := by
  cases v
  simp [status,compliance,← relief_is_separate]
  grind

def delivered : Performance :=
  ⟨none,none,true,none,none,some ⟨⟨2026,2,2⟩,true,60000,1⟩,true,true,false,true⟩

theorem notice_deadline_and_missing_dollar :
    (status delivered 60000).informationReturnAnd6721 = .satisfiedNotice202557 ∧
    (status delivered 60000).payorStatementAnd6722 = .satisfiedNotice202557 ∧
    (status delivered 60100).informationReturnAnd6721 = .outstandingWaiver6724a ∧
    (status {delivered with noticeTotal := some ⟨⟨2026,2,3⟩,true,60000,1⟩}
      60000).payorStatementAnd6722 = .outstandingConsiderPenalty := by decide +kernel

end TaxLaw.CheckFederalCarFurnishing
