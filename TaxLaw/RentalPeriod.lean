import TaxLaw.TenantEarnings
namespace TaxLaw.FinancingLaw
open Lean
open Issue
structure Development where
 residentialRentalApartFromMixedUseOrSingleRoom : Bool
 electionMadeAtIssue : Bool
 fiftyPctIncome : Bool
 boroughs : Nat
 population : Nat
 spansAllQualifiedPeriods : Bool
 counts : List TenantPeriod
 deriving Repr,ToJson,FromJson
def metropolis (x : Development) := x.boroughs==5 && x.population>5000000
def allocation142 (x : Development) :=
 x.residentialRentalApartFromMixedUseOrSingleRoom && x.electionMadeAtIssue &&
 x.spansAllQualifiedPeriods && !x.counts.isEmpty && x.counts.all (affordable x.fiftyPctIncome (metropolis x))
def Enough (x : Development) (p : TenantPeriod) : Prop :=
 0<p.units ∧ if x.fiftyPctIncome then
     p.countedAtOrBelowHalf≤p.units ∧ 5*p.countedAtOrBelowHalf≥p.units
   else p.countedAtOrBelowSixty≤p.units ∧
      (if x.boroughs=5 ∧ x.population≥5000001 then 4*p.countedAtOrBelowSixty≥p.units
       else 5*p.countedAtOrBelowSixty≥2*p.units)
theorem fraction142 (x : Development) (p : TenantPeriod) :
 affordable x.fiftyPctIncome (metropolis x) p ↔ Enough x p := by
 cases h:x.fiftyPctIncome <;>simp [affordable,metropolis,percentAtLeast,Enough,h] <;> grind
theorem all_times_elected_fraction (x : Development) (v : Bool) :
 some (allocation142 x)=some v ↔ (v ↔ x.residentialRentalApartFromMixedUseOrSingleRoom ∧ x.electionMadeAtIssue ∧
 x.spansAllQualifiedPeriods ∧ x.counts≠[] ∧ ∀ p∈x.counts, Enough x p) := by
 simp [allocation142,ExclusionLaw.sameAnswer v,fraction142,and_assoc]
structure RentalClock where
 firstDayTenPctOccupied : Date
 dateHalfOccupied : Date
 firstDayNoExemptPrivateDebtOutstanding : Date
 section8Terminates? : Option Date
 deriving Repr,ToJson,FromJson
def fifteen (x : RentalClock) := ISO.afterMonths x.dateHalfOccupied 180
def assistanceEnd (x : RentalClock) := (x.section8Terminates?.map California.Date.stamp).getD 0
def clockConfirmed (x : RentalClock) :=
 x.firstDayTenPctOccupied.valid && x.dateHalfOccupied.valid && (fifteen x).valid &&
 x.firstDayNoExemptPrivateDebtOutstanding.valid && x.section8Terminates?.all California.Date.valid &&
 x.firstDayTenPctOccupied.stamp≤x.dateHalfOccupied.stamp
def rentalWindow (x : RentalClock) : Option (Nat × Nat) :=
 if clockConfirmed x then some (x.firstDayTenPctOccupied.stamp,
  projectEnd (fifteen x).stamp x.firstDayNoExemptPrivateDebtOutstanding.stamp (assistanceEnd x)) else none
theorem latest_ending_date (x : RentalClock) (v : Nat × Nat) :
 rentalWindow x=some v ↔ clockConfirmed x ∧ v.1=x.firstDayTenPctOccupied.stamp ∧
 v.2≥(fifteen x).stamp ∧ v.2≥x.firstDayNoExemptPrivateDebtOutstanding.stamp ∧ v.2≥assistanceEnd x ∧
 (v.2=(fifteen x).stamp ∨ v.2=x.firstDayNoExemptPrivateDebtOutstanding.stamp ∨ v.2=assistanceEnd x) := by
 cases v;simp [rentalWindow,projectEnd];grind
-- Annual income review and annual certification are distinct.
structure Operator where
 electionAndWithinQualifiedPeriod : Bool
 someNewOccupantOverLimitDuringYear : Bool
 didNotFileAsPrescribed : Bool
 shownReasonableCauseNoWillfulNeglect : Bool
 deriving Repr,ToJson,FromJson
def operatorFee (x : Operator) :=
 yearlyCertificate (x.electionAndWithinQualifiedPeriod && x.didNotFileAsPrescribed)
                   x.shownReasonableCauseNoWillfulNeglect
def operatorDuties (x : Operator) :=
 (x.electionAndWithinQualifiedPeriod,
  x.electionAndWithinQualifiedPeriod && x.someNewOccupantOverLimitDuringYear,operatorFee x)
theorem annual_review_and_certificate (x : Operator) (v : Bool × Bool × Nat) :
 some (operatorDuties x)=some v ↔ v.1=x.electionAndWithinQualifiedPeriod ∧
 (v.2.1 ↔ v.1 ∧ x.someNewOccupantOverLimitDuringYear) ∧
 v.2.2=(if v.1 && x.didNotFileAsPrescribed && !x.shownReasonableCauseNoWillfulNeglect then 100 else 0) := by
 rcases v with ⟨a,b,c⟩;simp [operatorDuties,operatorFee,yearlyCertificate,ExclusionLaw.sameAnswer b];grind
def payableOnDemand (x : Operator × Bool) : Nat := if x.2 then operatorFee x.1 else 0
theorem notice_and_demand (x : Operator × Bool) (v : Nat) :
 some (payableOnDemand x)=some v ↔
 (if x.1.electionAndWithinQualifiedPeriod ∧ x.2 ∧ x.1.didNotFileAsPrescribed ∧ ¬x.1.shownReasonableCauseNoWillfulNeglect
 then v=100 else v=0) := by
 simp [payableOnDemand,operatorFee,yearlyCertificate];grind
end TaxLaw.FinancingLaw
