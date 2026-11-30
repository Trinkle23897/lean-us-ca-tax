import TaxLaw.DisasterPenaltyRelief
import TaxLaw.ExciseModifiedRates

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive Calamity where
  | fire | flood | storm | tidalWave | earthquake | similarPublicCalamity | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure PeriodExtension where
  withinThisPart : Bool
  duty : Duty
  goodCause : Bool
  event : Calamity
  deferredStampsOrMeterSettings : Bool
  due : Date
  request : Option Date
  grantedUntil : Option Date
  principalCents : Nat
  paidOn : Option Date
  observations : Observations
  deriving Repr, ToJson, FromJson
def grantBy (r : PeriodExtension) (limit : Option Date) :=
  r.grantedUntil.filter fun endDay => endDay.valid && r.due.stamp < endDay.stamp &&
    limit.any (fun d => endDay.stamp ≤ d.stamp)
def extensionLimit (src : String) (routine : List Duty) (r : PeriodExtension) : Option Date := do
  let disaster := r.event != .other
  let duties := if disaster then [Duty.report,.taxReturn,.payment] else routine
  guard (r.withinThisPart && reliefDuty duties r.duty && r.due.valid && r.request.all Date.valid)
  let stampDebt := r.deferredStampsOrMeterSettings && reliefDuty [.payment] r.duty
  let limits ← ElectronicExcise.maxExtension (src == "30185") stampDebt (src == "32253")
    (src == "41054") r.goodCause disaster r.due r.request
  return limits.1
def stampLimit (p : PeriodExtension) : Option Date := do
  let cut := California.Statute.plusDays 5 p.due
  guard (p.withinThisPart && reliefDuty [.payment] p.duty && p.deferredStampsOrMeterSettings &&
    p.goodCause && p.due.valid && p.request.any (fun d => d.valid && d.stamp ≤ cut.stamp))
  return cut
def extendRow (allowed : Bool) (r : PeriodExtension) (limit : Option Date) (text : String) : List (Norm Effect) :=
  let actual := grantBy r limit
  [clause (allowed && limit.isSome) False (.instruction text),
   clause (allowed && limit.isSome) False (.deadline (limit.getD r.due)),
   clause (allowed && actual.isSome) False (.deadline (actual.getD r.due)),
   clause (allowed && r.grantedUntil.isSome && actual.isNone) False
      (.review "Check statutory basis, request, due date and actual grant.")]
def stampRows (src : String) (p : PeriodExtension) : Plan Effect :=
  ⟨src,[extendRow true p (stampLimit p) "May extend payment for deferred stamps or meter register settings by up to five days."]⟩
def interestRow (covered : Bool) (p : PeriodExtension) (principal : Nat) : List (Norm Effect) :=
  let calculated := p.paidOn.bind (monthlyAfterDue principal p.observations p.due)
  [clause covered False (.instruction "Pay §6591.5 monthly interest, including fractions of months, from the original due date to payment."),
   clause (covered && calculated.isSome) False (.cents (calculated.getD 0)),
   clause (covered && calculated.isNone) False (.review "Verify payment date, rate and chargeable months, particularly for a due date within a month.")]
def calamityMeaning (r : PeriodExtension) :=
  directRow (r.event != .other) "Qualifying public calamity regardless of whether due to natural causes."
def extensionScopeRows (src : String) (routine : List Duty) (p : PeriodExtension) : Plan Effect :=
  let disaster := p.event != .other
  let cap := extensionLimit src routine p
  let actual := grantBy p cap
  let paidWithin := p.paidOn.any (fun d => d.valid && actual.any (fun last => d.stamp ≤ last.stamp))
  let ordinary := extendRow (!disaster) p cap (if src == "32253"
     then "For good cause may extend a report or payment by up to a month."
     else "On a timely request and good cause may grant up to a month's extension at any time.")
  let special := [clause (src == "30185" && !disaster && reliefDuty [.payment] p.duty && p.deferredStampsOrMeterSettings)
    False (Effect.instruction "Consult §30172 for deferred stamps or meter settings.")]
  let base := [ordinary ++ special,
    extendRow disaster p cap "On timely request may grant a disaster extension up to three months at any time.",
    calamityMeaning p]
  let interest := interestRow (actual.isSome && (src != "32253" || paidWithin)) p p.principalCents
  ⟨src,if src == "41054" then base else base ++ [interest]⟩

structure BudgetExtension where
  period : PeriodExtension
  budgetBasis : Bool
  budgetYear : Nat
  asOf : Date
  adopted : Option Date
  stateCreditorUnpaidBecauseOfLateBudget : Bool
  owedByStateAtPaymentDueCents : Nat
  deriving Repr, ToJson, FromJson
def lateBudget (q : BudgetExtension) :=
  let deadline := (Date.mk q.budgetYear 7 1).stamp
  q.asOf.valid && deadline < q.asOf.stamp &&
    q.adopted.all (fun d => d.valid && deadline < d.stamp && d.stamp ≤ q.asOf.stamp)
def eligibleBudget (q : BudgetExtension) :=
  let p := q.period
  q.budgetBasis && p.withinThisPart && reliefDuty [.taxReturn,.payment] p.duty && p.due.valid &&
    lateBudget q && q.stateCreditorUnpaidBecauseOfLateBudget &&
    p.request.any (fun d => d.valid && d.stamp ≤ q.asOf.stamp)
def budgetLimit (q : BudgetExtension) : Option Date := do
  guard (eligibleBudget q)
  let adopted ← q.adopted
  let monthEnd := ElectronicExcise.monthEnd (Procedure.months adopted 1)
  return Procedure.later monthEnd (some (Procedure.months q.period.due 1))
def budgetExtensionRows (src : String) (q : BudgetExtension) : Plan Effect :=
  let p := q.period
  let disaster := !q.budgetBasis && p.event != .other
  let ordinary := !q.budgetBasis && !disaster
  let standard := extensionLimit src [.taxReturn,.payment] p
  let standardGrant := (grantBy p standard).isSome
  let budget := eligibleBudget q
  let budgetCeiling := budgetLimit q
  let budgetGrant := (grantBy p budgetCeiling).isSome
  let balance := p.principalCents-q.owedByStateAtPaymentDueCents
  ⟨src,[
    extendRow ordinary p standard "On timely request and good cause may grant up to one month at any time.",
    interestRow (ordinary && standardGrant) p p.principalCents,
    directRow budget "May grant an extension exceeding one month.",
    directRow (lateBudget q) "Budget not adopted by July 1.",
    directRow q.stateCreditorUnpaidBecauseOfLateBudget "State creditor unpaid because of late budget.",
    extendRow q.budgetBasis p budgetCeiling "Maximum is the later of month-end after adoption or one month after the due date." ++
      [clause (budget && budgetCeiling.isNone) False (.review "Recompute the outer limit when the budget is adopted.")],
    interestRow (budgetGrant && balance > 0) p balance ++
      [clause budgetGrant False (.instruction "Exclude the portion owed by the state on the original payment due date."),
       clause budgetGrant False (.cents (min p.principalCents q.owedByStateAtPaymentDueCents))],
    extendRow disaster p standard "On timely request may grant up to three months for a disaster at any time.",
    interestRow (disaster && standardGrant) p p.principalCents,
    calamityMeaning p]⟩
def requestExample : PeriodExtension :=
  ⟨true,.payment,true,.other,true,⟨2025,1,31⟩,some ⟨2025,2,5⟩,some ⟨2025,2,5⟩,
    120000,some ⟨2025,2,1⟩,ordinaryObservations⟩
theorem stamps_disaster_and_report :
    stampLimit requestExample = some ⟨2025,2,5⟩ ∧
    extensionLimit "30185" [.payment] requestExample = none ∧
    extensionLimit "30185" [.payment] {requestExample with event := .fire} = some ⟨2025,4,30⟩ ∧
    extensionLimit "32253" [.report,.payment] {requestExample with duty := .report, request := none} = some ⟨2025,2,28⟩ ∧
    extensionLimit "32253" [.report,.payment] {requestExample with duty := .taxReturn} = none :=
  by decide +kernel
def budgetExample : BudgetExtension :=
  let p := {requestExample with
    due := ⟨2025,7,31⟩
    request := some ⟨2025,7,20⟩
    grantedUntil := some ⟨2025,9,30⟩
    paidOn := some ⟨2025,8,14⟩}
  ⟨p,true,2025,⟨2025,8,15⟩,some ⟨2025,8,4⟩,true,50000⟩
theorem budget_month_end :
    budgetLimit budgetExample = some ⟨2025,9,30⟩ ∧
    budgetLimit {budgetExample with adopted := some ⟨2025,7,1⟩} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
