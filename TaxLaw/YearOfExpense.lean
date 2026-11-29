import TaxLaw.LocalBusinessLosses
namespace TaxLaw.CarryLaw
open Lean
-- IRC §461(a)–(g). Establish the actual admission of an
-- underlying deduction/credit outside this timing analysis.
structure Booking where
 properYearUnderMethod : Nat
 yearOfDeath : Option Nat
 accrual : Bool
 arisesOnlyByDeath : Bool
 derivesFromTaxTimingActionAfter1960 : Bool
 yearButForAcceleration : Nat
 allIncludingSuccessorsWouldLose : Bool
 deriving Repr,FromJson,ToJson
def recordYear (x : Booking) :=
 if x.accrual && x.derivesFromTaxTimingActionAfter1960 && !x.allIncludingSuccessorsWouldLose
 then max x.properYearUnderMethod x.yearButForAcceleration else x.properYearUnderMethod
def allowedIn (x : Booking) : Option Nat :=
 let n:=recordYear x
 if x.accrual && x.arisesOnlyByDeath && x.yearOfDeath==some n then none else some n
theorem return_of_decedent (x : Booking) (v : Option Nat) :
 some (allowedIn x)=some v ↔
 let deferred:=x.accrual ∧ x.derivesFromTaxTimingActionAfter1960 ∧
   x.properYearUnderMethod<x.yearButForAcceleration ∧ ¬x.allIncludingSuccessorsWouldLose
 let n:=if deferred then x.yearButForAcceleration else x.properYearUnderMethod
 let barred:=x.accrual ∧ x.arisesOnlyByDeath ∧ x.yearOfDeath=some n
 (barred ∧ v=none) ∨ (¬barred ∧ v=some n) := by
 unfold allowedIn recordYear;grind

structure RealtyMethod where
 accrual : Bool
 definitePeriod : Bool
 electedFirstYearByExtendedDeadline : Bool
 electionWithSecretaryConsent : Bool
 amount : Nat
 periodDays : Nat
 daysHere : Nat
 deriving Repr,FromJson,ToJson
-- Optional pair is an exact numerator and denominator.
def overPeriod (x : RealtyMethod) :=
 if !(x.accrual && x.definitePeriod &&
    (x.electedFirstYearByExtendedDeadline || x.electionWithSecretaryConsent))
 then some (none : Option (Nat × Nat))
 else if x.periodDays=0 ∨ x.daysHere>x.periodDays then none
 else some (some (x.amount*x.daysHere,x.periodDays))
theorem tax_election (x : RealtyMethod) (v : Option (Nat × Nat)) :
 overPeriod x=some v ↔
 let ok:=x.accrual ∧ x.definitePeriod ∧ (x.electedFirstYearByExtendedDeadline ∨ x.electionWithSecretaryConsent)
 (ok ∧ 0<x.periodDays ∧ x.daysHere≤x.periodDays ∧ v=some (x.amount*x.daysHere,x.periodDays)) ∨
 (¬ok ∧ v=none) := by
 simp [overPeriod];grind

structure Deposits where
 mutualWithoutSharesDomesticBLoanOrCooperativeBank : Bool
 dividendOrInterestPaidOrCredited : Bool
 onDemandOnlyCustomaryNotice : Bool
 noRegulatoryException : Bool
 periodMonths : Nat
 amountForPeriodsBeyondTwelveMonths : Nat
 deriving Repr,FromJson,ToJson
def laterBySecretary (x : Deposits) :=
 if x.mutualWithoutSharesDomesticBLoanOrCooperativeBank && x.dividendOrInterestPaidOrCredited &&
   x.onDemandOnlyCustomaryNotice && x.noRegulatoryException && x.periodMonths>12
 then x.amountForPeriodsBeyondTwelveMonths else 0
theorem later_interest (x : Deposits) (v : Nat) :
 some (laterBySecretary x)=some v ↔
 v=if x.mutualWithoutSharesDomesticBLoanOrCooperativeBank ∧ x.dividendOrInterestPaidOrCredited ∧
      x.onDemandOnlyCustomaryNotice ∧ x.noRegulatoryException ∧ 12<x.periodMonths
   then x.amountForPeriodsBeyondTwelveMonths else 0 := by
 simp [laterBySecretary,and_assoc];grind
structure Dispute where
 assertedAndContested : Bool
 transferredForSatisfaction : Bool
 stillContestedAfter : Bool
 otherwiseAllowedAfterEconomicPerformance : Option Nat
 foreignOrPossessionIncomeWarOrExcessProfitsTax : Bool
 yearTransferred : Nat
 deriving Repr,FromJson,ToJson
def inTransferYear (x : Dispute) :=
 x.assertedAndContested && x.transferredForSatisfaction && x.stillContestedAfter &&
 !x.foreignOrPossessionIncomeWarOrExcessProfitsTax &&
 x.otherwiseAllowedAfterEconomicPerformance.any (· ≤ x.yearTransferred)
theorem contested_item (x : Dispute) (v : Bool) :
 some (inTransferYear x)=some v ↔ (v ↔
 x.assertedAndContested ∧ x.transferredForSatisfaction ∧ x.stillContestedAfter ∧
 ¬x.foreignOrPossessionIncomeWarOrExcessProfitsTax ∧
 ∃ n, x.otherwiseAllowedAfterEconomicPerformance=some n ∧ n≤x.yearTransferred) := by
 cases h:x.otherwiseAllowedAfterEconomicPerformance <;>simp [inTransferYear,h];grind
structure Points where
 cash : Bool
 allocableUseOrForbearanceAfterYear : Nat
 pointsWithinThatAmount : Nat
 purchaseOrImprovementSecuredByPrincipalResidence : Bool
 establishedLocalPractice : Bool
 generallyChargedHere : Nat
 deriving Repr,FromJson,ToJson
def deferredInterest (x : Points) :=
 if x.pointsWithinThatAmount>x.allocableUseOrForbearanceAfterYear then none else
 let excepted:=if x.purchaseOrImprovementSecuredByPrincipalResidence && x.establishedLocalPractice
               then min x.pointsWithinThatAmount x.generallyChargedHere else 0
 some (if x.cash then x.allocableUseOrForbearanceAfterYear-excepted else 0)
theorem points_excess (x : Points) (n : Nat) :
 deferredInterest x=some n ↔ x.pointsWithinThatAmount≤x.allocableUseOrForbearanceAfterYear ∧
 (¬x.cash → n=0) ∧
 (x.cash → n+(if x.purchaseOrImprovementSecuredByPrincipalResidence ∧ x.establishedLocalPractice
 then min x.pointsWithinThatAmount x.generallyChargedHere else 0)=x.allocableUseOrForbearanceAfterYear) := by
 unfold deferredInterest;grind
end TaxLaw.CarryLaw
