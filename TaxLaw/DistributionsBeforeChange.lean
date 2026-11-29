import TaxLaw.ChangesUnderSevenPay
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
/-- §7702A(e)(2) starts the contract year with the first
    covered month, which need not be January. -/
def monthsSince (first paid : Date) := (12*paid.year + paid.month)-(12*first.year+first.month)
def contractNumber (first d : Date) := monthsSince first d/12+1
theorem twelve_month_intervals (f d : Date) (y : Nat) :
    contractNumber f d=y ↔ 0<y ∧ 12*(y-1)≤monthsSince f d ∧ monthsSince f d<12*y := by
  unfold contractNumber;omega
structure BeforeChange where
 firstCoveredMonth : Date
 datePaid : Date
 changeOn : Date
 reducesSurrender : Bool
 anticipationUnderRegulationsOtherwiseEstablished : Option Bool
 deriving Repr,ToJson,FromJson
def datesDecided (p : BeforeChange) :=
 p.firstCoveredMonth.valid && p.firstCoveredMonth.day==1 && p.datePaid.valid && p.changeOn.valid &&
 p.firstCoveredMonth.stamp≤p.datePaid.stamp && p.firstCoveredMonth.stamp≤p.changeOn.stamp &&
 (ISO.afterMonths p.datePaid 24).valid
def yearsBefore (p : BeforeChange) :=
 p.datePaid.stamp<p.changeOn.stamp && p.changeOn.stamp≤(ISO.afterMonths p.datePaid 24).stamp
def beyondChangeYear (p : BeforeChange) :=
 contractNumber p.firstCoveredMonth p.datePaid≥contractNumber p.firstCoveredMonth p.changeOn |> decide
/-- For §7702(f)(7)(E) ask only about anticipatory payments.
    For §7702A(d) ask whether a failure already established
    affects this distribution, including same-year payments. -/
def backTest (seven : Bool) (p : BeforeChange) :=
 if !datesDecided p then none
 else if seven && beyondChangeYear p then some true
 else if p.datePaid.stamp≥p.changeOn.stamp then some false
 else if yearsBefore p && (seven || p.reducesSurrender) then some true
 else p.anticipationUnderRegulationsOtherwiseEstablished
def InSameOrLater (seven : Bool) (p : BeforeChange) :=
 seven ∧ contractNumber p.firstCoveredMonth p.changeOn≤contractNumber p.firstCoveredMonth p.datePaid
def EarlierDeemed (seven : Bool) (p : BeforeChange) :=
 p.datePaid.stamp<p.changeOn.stamp ∧ (seven ∨ p.reducesSurrender) ∧
 p.changeOn.stamp≤(ISO.afterMonths p.datePaid 24).stamp
theorem two_lookbacks (seven : Bool) (p : BeforeChange) (v : Bool) :
 backTest seven p=some v ↔ datesDecided p ∧
   ((v=true ∧ (InSameOrLater seven p ∨ EarlierDeemed seven p)) ∨
    (¬InSameOrLater seven p ∧ ¬EarlierDeemed seven p ∧
       ((p.changeOn.stamp≤p.datePaid.stamp ∧ v=false) ∨
        (p.datePaid.stamp<p.changeOn.stamp ∧ p.anticipationUnderRegulationsOtherwiseEstablished=some v)))) := by
  unfold backTest yearsBefore beyondChangeYear InSameOrLater EarlierDeemed;grind
def beforeFailure (d : Nat) : BeforeChange :=
 ⟨⟨2020,11,1⟩,⟨2023,9,d⟩,⟨2025,9,20⟩,false,some false⟩
end TaxLaw.DefinitionLaw
