import TaxLaw.QualificationThroughCoverage
import TaxLaw.KeyWorkersAndVesting

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw California

structure PensionWithdrawn where
  earlierWithdrawn : Nat
  earlierElectionOnTerminationOrOtherPermitted : Bool
  terminatedAndEntireVestedPaid : Bool
  lessThanAccruedValue : Bool
  withdrawalOfMandatoryAmounts : Bool
  vestedAtWithdrawalBP : Nat
  planRequiresRestoration : Bool
  proportionalPre1974Only : Bool
  withdrawalDate : Date
  forSeparation : Bool
  firstReemployment : Option Date
  endFirstFiveBreaks : Option Date
  planUsesPermittedTimeLimit : Bool
  requiredInterest : Nat
  repaid : Nat
  repaidOn : Option Date
  deriving Repr, ToJson, FromJson

def pensionRepaymentLimit (q : PensionWithdrawn) : Option Date :=
  if !q.planUsesPermittedTimeLimit then none
  else if !q.forSeparation then some (ISO.afterMonths q.withdrawalDate 60)
  else
    let a := q.firstReemployment.map (fun d => ISO.afterMonths d 60)
    match a,q.endFirstFiveBreaks with
    | some x,some y => if x.stamp < y.stamp then a else some y
    | none,b => b
    | b,none => b

def restoredOnRepayment (db : Bool) (q : PensionWithdrawn) : Bool :=
  q.earlierWithdrawn > 0 && q.repaid ≥ q.earlierWithdrawn+(if db then q.requiredInterest else 0) &&
    q.withdrawalDate.valid && q.repaidOn.any (fun d =>
      d.valid && q.withdrawalDate.stamp ≤ d.stamp &&
      (pensionRepaymentLimit q).all (fun limit => limit.valid &&
        if q.forSeparation then d.stamp < limit.stamp else d.stamp ≤ limit.stamp))

def vestedWithdrawalSafe (x : PensionWithdrawn) :=
  x.proportionalPre1974Only || (x.vestedAtWithdrawalBP < 5000 && x.planRequiresRestoration)

def creditFromWithdrawnService (db : Bool) (x : PensionWithdrawn) :=
  let ordinary := (x.terminatedAndEntireVestedPaid && x.earlierWithdrawn ≤ 7000) ||
    x.earlierElectionOnTerminationOrOtherPermitted
  let restored := x.lessThanAccruedValue && x.firstReemployment.isSome && restoredOnRepayment db x
  !ordinary || restored

structure IndividualPensionHistory where
  employment : PlanServiceWindow
  definedBenefit : Bool
  applicableDB411a13 : Bool
  topHeavyVestingApplies : Bool
  cliff : Bool
  employeeContribution : Bool
  creditForPrebreakBenefitsOnly : Bool
  annuityContractsOnly : Bool
  otherCreditedService : Nat
  statedVestedPercent : Nat
  withdrawal : Option PensionWithdrawn
  planNormalAge : Nat
  ageNowInMonths : Nat
  ageAtAdmissionInMonths : Nat
  completedServiceAlternativeAtMonths : Option Nat
  statutoryServiceYears : Nat
  earlierAgeTermBy20141208 : Bool
  participatesBy20170101 : Bool
  employedByMaintainerBy20170101 : Bool
  electedExcludedRolloverPresentValue : Nat
  fullPresentValue : Nat
  dividend404k : Bool
  immediatePayoutProposed : Bool
  consentToCashOut : Bool
  clausesReinstatementAndOtherRestrictionsReviewed : Bool
  deriving Repr, ToJson, FromJson

def countedVestingYears (q : IndividualPensionHistory) :=
  let p := q.employment
  let excludePost := p.priorConsecutiveBreaks ≥ 5 && q.creditForPrebreakBenefitsOnly &&
    (q.annuityContractsOnly || !q.definedBenefit)
  q.otherCreditedService + if excludePost then p.retainedPrebreakYears else mandatoryYearsAfterReentry false p

def earlyServiceDateAvailable (q : IndividualPensionHistory) :=
  q.definedBenefit && q.earlierAgeTermBy20141208 && 30 ≤ q.statutoryServiceYears &&
    (q.participatesBy20170101 || q.employedByMaintainerBy20170101)

def planRetirementMonth (q : IndividualPensionHistory) :=
  let normal := min (12*q.planNormalAge) (max 780 (q.ageAtAdmissionInMonths+60))
  if earlyServiceDateAvailable q then min normal (q.completedServiceAlternativeAtMonths.getD normal) else normal

def protectedVesting (q : IndividualPensionHistory) :=
  minimumVested ⟨q.definedBenefit,q.applicableDB411a13,q.topHeavyVestingApplies,q.cliff,
    q.employeeContribution,decide (q.ageNowInMonths ≥ planRetirementMonth q),countedVestingYears q⟩

def consentNeededToClose (q : IndividualPensionHistory) :=
  q.immediatePayoutProposed && !q.dividend404k && q.fullPresentValue-q.electedExcludedRolloverPresentValue > 7000
end TaxLaw.CorporateEarningsLaw
