import TaxLaw.CheckCaliforniaPropertyCalendar

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure CountyBill where
  roll : Roll
  securedRoll : Bool
  taxDueCents : Nat
  mailedToAddressOnRoll : Bool
  sentToEmailSuppliedAndAuthorizedByTaxpayer : Bool
  assesseeOrFeeOwnerDemonstratedFailureToSendCausedDelinquency : Bool
  /-- Latest mailing or transmission of the governing bill, including
      a late, amended or corrected bill. -/
  billDay : Option Int
  fullPrincipalPaidDay : Option Int
  proceduresRecommendedByCollector : Bool
  supervisorsAuthorizedProcedures : Bool
  collectorEstablishedProcedures : Bool
  proceduresIncludeNewOwnerProvision : Bool
  acquiredAfterLienDate : Bool
  assesseeOrOwnerProvedToCollectorThatNoNoticeCausedDelinquency : Bool
  june30OfFiscalYearNamedAsAssessee : Int
  collectorRecommendsCancellation : Bool
  deriving Repr, ToJson, FromJson

structure BillingDuty where
  mailOrTransmitBillOrCopyBy : Option California.Date
  nonreceiptAloneReleasesLienOrBarsPenalty : Bool
  penaltyFreePeriodAtLeastDays : Nat
  mustCancelPenalty : Bool
  mayConsiderCancellationUnderCountyProcedures : Bool
  supervisorsMayCancelByResolutionForNewOwner : Bool
  deriving Repr, DecidableEq, ToJson

def thirtyDayPayment (x : CountyBill) : Bool :=
  x.billDay.any fun sent => x.fullPrincipalPaidDay.any fun paid => sent ≤ paid && paid ≤ sent + 30

def cancelForBill (x : CountyBill) : Bool :=
  (!x.mailedToAddressOnRoll && !x.sentToEmailSuppliedAndAuthorizedByTaxpayer &&
   x.assesseeOrFeeOwnerDemonstratedFailureToSendCausedDelinquency) || thirtyDayPayment x

def mandatoryBillRelief (x : CountyBill) : Prop :=
  (x.assesseeOrFeeOwnerDemonstratedFailureToSendCausedDelinquency ∧
   ¬(x.mailedToAddressOnRoll ∨ x.sentToEmailSuppliedAndAuthorizedByTaxpayer)) ∨
   (∃ paid sent, x.fullPrincipalPaidDay = some paid ∧ x.billDay = some sent ∧ 0 ≤ paid - sent ∧ paid - sent ≤ 30)

theorem cancelForBill_agrees (x : CountyBill) :
    cancelForBill x = true ↔ mandatoryBillRelief x := by
  simp [cancelForBill,mandatoryBillRelief,thirtyDayPayment,Option.any_eq_true]; grind

def billingRun (x : CountyBill) : Outcome BillingDuty :=
  let procedures := x.proceduresRecommendedByCollector && x.supervisorsAuthorizedProcedures &&
    x.collectorEstablishedProcedures
  ordinaryWhen x.securedRoll
    ⟨if x.taxDueCents > 0 then some ⟨x.roll.fiscalYear.start,11,1⟩ else none,
     false,30,cancelForBill x,procedures,
     procedures && x.proceduresIncludeNewOwnerProvision && x.acquiredAfterLienDate &&
     x.assesseeOrOwnerProvedToCollectorThatNoNoticeCausedDelinquency && x.collectorRecommendsCancellation &&
     x.fullPrincipalPaidDay.any (· ≤ x.june30OfFiscalYearNamedAsAssessee)⟩

def billingLaw (x : CountyBill) : Outcome BillingDuty → Prop :=
  effectLaw x.securedRoll fun a =>
    (a.mailOrTransmitBillOrCopyBy = if x.taxDueCents = 0 then none else some ⟨x.roll.fiscalYear.start,11,1⟩) ∧
    ¬a.nonreceiptAloneReleasesLienOrBarsPenalty ∧ a.penaltyFreePeriodAtLeastDays = 30 ∧
    (a.mustCancelPenalty ↔ mandatoryBillRelief x) ∧
    (a.mayConsiderCancellationUnderCountyProcedures ↔ x.supervisorsAuthorizedProcedures ∧
      x.proceduresRecommendedByCollector ∧ x.collectorEstablishedProcedures) ∧
    (a.supervisorsMayCancelByResolutionForNewOwner ↔
      (∃ paid, x.fullPrincipalPaidDay = some paid ∧ paid ≤ x.june30OfFiscalYearNamedAsAssessee) ∧
      x.assesseeOrOwnerProvedToCollectorThatNoNoticeCausedDelinquency ∧ x.acquiredAfterLienDate ∧
      x.collectorRecommendsCancellation ∧ x.proceduresIncludeNewOwnerProvision ∧
      a.mayConsiderCancellationUnderCountyProcedures)

theorem billing_agrees (x : CountyBill) (y : Outcome BillingDuty) :
    billingRun x = y ↔ billingLaw x y := by
  apply effect_agrees Iff.rfl
  rintro ⟨whenDue,a,b,c,d,e⟩
  rw [BillingDuty.mk.injEq, bool_equivalence _ c,bool_equivalence _ d,bool_equivalence _ e]
  simp [Option.any_eq_true,cancelForBill_agrees]; grind

def correctedBill : CountyBill :=
  ⟨sampleCounty false,true,10000,true,false,false,some 334,some 364,
   true,true,true,true,false,false,546,false⟩

def billing : Rule := rule billingLaw billingRun billing_agrees correctedBill

theorem corrected_thirty_not_thirty_one :
    cancelForBill correctedBill = true ∧
    cancelForBill {correctedBill with fullPrincipalPaidDay := some 365} = false ∧
    cancelForBill {correctedBill with
       billDay := none
       mailedToAddressOnRoll := false
       assesseeOrFeeOwnerDemonstratedFailureToSendCausedDelinquency := true} = true := by decide +kernel

end TaxLaw.CheckCalifornia
