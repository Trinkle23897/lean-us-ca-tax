import TaxLaw.AgencyCosts
namespace TaxLaw.TraderRights
open Lean Procedure SourceReading Merchants
inductive Forum where
  | irs | federalByOrAgainstUS | ftb | equalizationBoard | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure Communication where
  forum : Forum
  noncriminalTax : Bool
  practitionerUnder31USC330 : Bool
  privilegedIfAttorneyUnderApplicableLaw : Bool
  withinFederalTaxScope : Bool
  stateAdviceOrRelatedFederalAdvice : Bool
  licensingDisciplineProceeding : Bool
  writtenPromotionWithinFederalShelterExclusion : Bool
  stateWrittenCorporateShelterPromotion : Bool
  communicationDate : Date
  deriving ToJson, FromJson, Repr
def common (q : Communication) :=
  q.noncriminalTax && q.practitionerUnder31USC330 && q.privilegedIfAttorneyUnderApplicableLaw
def federal (q : Communication) := common q && (q.forum == .irs || q.forum == .federalByOrAgainstUS) &&
  q.withinFederalTaxScope && !q.writtenPromotionWithinFederalShelterExclusion
def state (income : Bool) (q : Communication) :=
  common q && q.forum == (if income then .ftb else .equalizationBoard) &&
    q.stateAdviceOrRelatedFederalAdvice && !q.licensingDisciplineProceeding &&
    !q.stateWrittenCorporateShelterPromotion && q.communicationDate.stamp ≥ 20091011
def federalAdvice : Article "US:7525" := ⟨onFacts federal⟩
def ftbAdvice : Article "CA:21028" := ⟨onFacts (state true)⟩
def boardAdvice : Article "CA:7099.1" := ⟨onFacts (state false)⟩
theorem distinct_forum (q : Communication) :
    (federal q → state true q = false ∧ state false q = false) ∧
    (state true q → state false q = false) := by
  cases f : q.forum <;> simp [federal,state,f]

structure Exchange where
  intentionalSettlementTradeForTaxpayerAdviceInfo : Bool
  attorneyOrCPA : Bool
  enrolledAgent : Bool
  preparer19169 : Bool
  purposePerpetrateFraudOrCrime : Bool
  discoverableWithReasonableCare : Date
  brought : Date
  certifiedInvestigation : Bool
  certifiedChargesOrProsecution : Bool
  liabilityFound : Bool
  directProximateDamagesWithoutPenaltiesOrSanctionLosses : Nat
  actionCosts : Nat
def enticed (us : Bool) (x : Exchange) :=
  x.intentionalSettlementTradeForTaxpayerAdviceInfo && !x.purposePerpetrateFraudOrCrime &&
    (x.attorneyOrCPA || (if us then x.enrolledAgent else x.preparer19169)) &&
    (us || x.brought.year ≥ 1998) && x.brought.stamp ≤ (months x.discoverableWithReasonableCare 24).stamp
def damages (us : Bool) := direct (enticed us) (fun q =>
   (if us then "exclusive federal district court" else "exclusive state superior court",
    q.certifiedChargesOrProsecution || us && q.certifiedInvestigation,
    if q.liabilityFound then min 50000000
      (q.directProximateDamagesWithoutPenaltiesOrSanctionLosses+q.actionCosts) else 0))
def enticeIRS : Article "US:7435" := ⟨damages true⟩
def enticeFTB : Article "CA:21022" := ⟨damages false⟩
end TaxLaw.TraderRights
