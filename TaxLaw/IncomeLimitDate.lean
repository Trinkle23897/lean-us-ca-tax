import TaxLaw.GovernmentClaim
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
open Procedure (months)
open California.Statute (plusDays)
-- One liability satisfied by payment or by application of an
-- overpayment against that liability. In the second case the
-- application, not the date of the original excess, starts the year.
inductive PaidTax where
  | remitted (onDay : Date)
  | satisfiedByCredit (creditAllowed : Date)
  deriving Repr,ToJson,FromJson
def PaidTax.on : PaidTax → Date
  | .remitted day | .satisfiedByCredit day => day
structure FTBPeriod where
  lastPrescribedReturnDate : Date
  payment : PaidTax
  ftbActionNotice : Option Date
  appealFinal19334 : Option Date
  hypotheticalSuit : Date
  deriving Repr,ToJson,FromJson
def caPeriods (x : FTBPeriod) := [months x.lastPrescribedReturnDate 48,months x.payment.on 12] ++
    (x.ftbActionNotice.toList ++ x.appealFinal19334.toList).map (plusDays 90)
def latestDay (x : FTBPeriod) :=
  let ordinary := Remedy.laterDate (months x.lastPrescribedReturnDate 48) (months x.payment.on 12)
  Remedy.withConsent (Remedy.withConsent ordinary (x.ftbActionNotice.map (plusDays 90)))
    (x.appealFinal19334.map (plusDays 90))
theorem latest_of_all (x : FTBPeriod) :
    latestDay x ∈ caPeriods x ∧ ∀ p ∈ caPeriods x, p.stamp ≤ (latestDay x).stamp := by
  cases a : x.ftbActionNotice <;> cases b : x.appealFinal19334 <;>
    simp [a,b,caPeriods,latestDay,Remedy.withConsent,Remedy.laterDate] <;> grind
theorem within_one (x : FTBPeriod) :
    x.hypotheticalSuit.stamp ≤ (latestDay x).stamp ↔
      ∃ d ∈ caPeriods x, x.hypotheticalSuit.stamp ≤ d.stamp := by
  obtain ⟨member,upper⟩ := latest_of_all x
  exact ⟨fun h => ⟨latestDay x,member,h⟩,fun ⟨d,included,h⟩ => Nat.le_trans h (upper d included)⟩
def validFTBDates (x : FTBPeriod) :=
  x.lastPrescribedReturnDate.valid && x.hypotheticalSuit.valid &&
  ([x.payment.on] ++ x.ftbActionNotice.toList ++ x.appealFinal19334.toList).all
    (fun d => d.valid && d.stamp ≤ x.hypotheticalSuit.stamp) &&
  x.appealFinal19334.all (fun t => x.ftbActionNotice.any (·.stamp ≤ t.stamp))
def ftbLimit (x : FTBPeriod) : Option LimitCheck :=
  if validFTBDates x then some ⟨latestDay x,x.hypotheticalSuit.stamp ≤ (latestDay x).stamp⟩ else none
def IncomeTimely (x : FTBPeriod) (y : LimitCheck) := validFTBDates x ∧
   y.throughDay = latestDay x ∧ (y.timely ↔ ∃ d ∈ caPeriods x, x.hypotheticalSuit.stamp ≤ d.stamp)
theorem taxable_recovery (x : FTBPeriod) (y : LimitCheck) :
    ftbLimit x = some y ↔ IncomeTimely x y := by
  unfold IncomeTimely;rw [←within_one];cases y;unfold ftbLimit;split <;> grind
end TaxLaw.LiteralLaw
