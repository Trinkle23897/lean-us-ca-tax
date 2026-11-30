import TaxLaw.RegisteredPartnershipWindows
import TaxLaw.RelatedIncomeCorrections
import TaxLaw.ClaimsOnLossAndOtherStateTax
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OrdinaryFranchisePeriodsQuestion where
  | ca19306 (facts : IncomeClaimClock)
  | ca19316 (facts : ReturnsAndCollectionLaw.TollTest)
  deriving Repr, ToJson, FromJson

def ordinaryFranchisePeriodsPlan : OrdinaryFranchisePeriodsQuestion → Plan Effect
  | .ca19306 x => ordinaryIncomeRows "19306" x
  | .ca19316 x => ftbTollRows "19316" x

abbrev ordinaryFranchisePeriodsRule := readPlan ordinaryFranchisePeriodsPlan
theorem ordinaryFranchisePeriods_cases (key : String) (x : OrdinaryFranchisePeriodsQuestion) (v : Judgments Effect) :
    resolve (ordinaryFranchisePeriodsRule key) x = some v ↔ permits (ordinaryFranchisePeriodsRule key) x v :=
  prescribed_effect _ _ _

inductive WaiverAndClaimPeriodsQuestion where
  | ca19065 (facts : LimitationConsents)
  | ca19067 (facts : LimitationConsents)
  | ca19308 (facts : LimitationConsents)
  | ca19309 (facts : LimitationConsents)
  deriving Repr, ToJson, FromJson

def waiverAndClaimPeriodsPlan : WaiverAndClaimPeriodsQuestion → Plan Effect
  | .ca19065 x => consentPeriodRows "19065" x
  | .ca19067 x => consentPeriodRows "19067" x
  | .ca19308 x => consentPeriodRows "19308" x
  | .ca19309 x => consentPeriodRows "19309" x

abbrev waiverAndClaimPeriodsRule := readPlan waiverAndClaimPeriodsPlan
theorem waiverAndClaimPeriods_cases (key : String) (x : WaiverAndClaimPeriodsQuestion) (v : Judgments Effect) :
    resolve (waiverAndClaimPeriodsRule key) x = some v ↔ permits (waiverAndClaimPeriodsRule key) x v :=
  prescribed_effect _ _ _

inductive RegisteredPartnershipTimesQuestion where
  | ca19063 (facts : RegisteredPartnership)
  | ca19313 (facts : RegisteredPartnership)
  deriving Repr, ToJson, FromJson

def registeredPartnershipTimesPlan : RegisteredPartnershipTimesQuestion → Plan Effect
  | .ca19063 x => registeredPeriodRows "19063" x
  | .ca19313 x => registeredPeriodRows "19313" x

abbrev registeredPartnershipTimesRule := readPlan registeredPartnershipTimesPlan
theorem registeredPartnershipTimes_cases (key : String) (x : RegisteredPartnershipTimesQuestion) (v : Judgments Effect) :
    resolve (registeredPartnershipTimesRule key) x = some v ↔ permits (registeredPartnershipTimesRule key) x v :=
  prescribed_effect _ _ _

inductive WorthlessItemAndInterestQuestion where
  | ca19312 (facts : WorthlessnessClaim)
  | ca19350 (facts : WorthlessnessClaim)
  deriving Repr, ToJson, FromJson

def worthlessItemAndInterestPlan : WorthlessItemAndInterestQuestion → Plan Effect
  | .ca19312 x => lossClaimRows "19312" x
  | .ca19350 x => lossClaimRows "19350" x

abbrev worthlessItemAndInterestRule := readPlan worthlessItemAndInterestPlan
theorem worthlessItemAndInterest_cases (key : String) (x : WorthlessItemAndInterestQuestion) (v : Judgments Effect) :
    resolve (worthlessItemAndInterestRule key) x = some v ↔ permits (worthlessItemAndInterestRule key) x v :=
  prescribed_effect _ _ _

inductive InterstateRefundClockQuestion where
  | ca19311x5 (facts : InterstatePayment)
  deriving Repr, ToJson, FromJson

def interstateRefundClockPlan : InterstateRefundClockQuestion → Plan Effect
  | .ca19311x5 x => otherStateClockRows "19311.5" x

abbrev interstateRefundClockRule := readPlan interstateRefundClockPlan
theorem interstateRefundClock_cases (key : String) (x : InterstateRefundClockQuestion) (v : Judgments Effect) :
    resolve (interstateRefundClockRule key) x = some v ↔ permits (interstateRefundClockRule key) x v :=
  prescribed_effect _ _ _

inductive IncomeItemShiftsQuestion where
  | ca19110 (facts : ChangedIncomeItem)
  | ca19314 (facts : ChangedIncomeItem)
  deriving Repr, ToJson, FromJson

def incomeItemShiftsPlan : IncomeItemShiftsQuestion → Plan Effect
  | .ca19110 x => shiftedItemRows "19110" x
  | .ca19314 x => shiftedItemRows "19314" x

abbrev incomeItemShiftsRule := readPlan incomeItemShiftsPlan
theorem incomeItemShifts_cases (key : String) (x : IncomeItemShiftsQuestion) (v : Judgments Effect) :
    resolve (incomeItemShiftsRule key) x = some v ↔ permits (incomeItemShiftsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
