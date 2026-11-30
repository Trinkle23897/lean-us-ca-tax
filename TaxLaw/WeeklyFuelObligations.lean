import TaxLaw.SupplierWeek
import TaxLaw.JeopardyLiabilities
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure WeeklyCredit where
  amountCents : Nat
  payee : Agency
  instrument : ExciseAssessment.Tender
  deriving Repr, ToJson, FromJson
def validWeeklyTender (p : WeeklyCredit) :=
  match p.instrument with
  | .person d minute => d.valid && minute < 1440
  | .cancellationOn d => d.valid
  | .none => false
structure FuelWeek where
  supplierUnderPart : Bool
  boardDeemsNecessary : Bool
  requirementImposed : Bool
  saturday : Date
  lastTaxableEvent : Option Date
  installmentCents : Nat
  filedOn : Option Date
  amountShownCents : Nat
  includesGallonsAndRequiredInformation : Bool
  payments : List WeeklyCredit
  /-- Last fully observed date, including local close and postmark. -/
  observedThrough : Date
  deriving Repr, ToJson, FromJson
def weeklyRecipient (diesel : Bool) := if diesel then Agency.board else .controller
def weekdayCutoff (q : FuelWeek) := California.Statute.plusDays 3 q.saturday
def secondFuelCutoff (q : FuelWeek) : Option Date := do
  let event ← q.lastTaxableEvent
  guard (event.valid && event.stamp ≤ q.saturday.stamp &&
    civilDay q.saturday ≤ civilDay event + 6)
  return Procedure.monthEndAfter event 1
def observedFuelWeek (q : FuelWeek) :=
  q.supplierUnderPart && q.requirementImposed && q.saturday.valid &&
    civilDay q.saturday % 7 == 5 && q.observedThrough.valid &&
    (weekdayCutoff q).stamp ≤ q.observedThrough.stamp && q.payments.all validWeeklyTender &&
    q.filedOn.all (fun day => day.valid && day.stamp ≥ q.saturday.stamp)
def weeklyCreditsBy (diesel : Bool) (q : FuelWeek) (last : Date) :=
  ((q.payments.filter (fun p => p.payee == weeklyRecipient diesel &&
     ExciseAssessment.beforeClose last p.instrument)).map WeeklyCredit.amountCents).sum
def weeklyReturnOnTime (q : FuelWeek) :=
  q.filedOn.any (fun day => day.valid && day.stamp ≤ (weekdayCutoff q).stamp)
def weeklyDefault (diesel : Bool) (q : FuelWeek) :=
  observedFuelWeek q && (!weeklyReturnOnTime q || weeklyCreditsBy diesel q (weekdayCutoff q) < q.installmentCents)
def weeklyFiveBasis (diesel : Bool) (q : FuelWeek) :=
  if observedFuelWeek q && q.filedOn.any (fun day => day.stamp ≤ q.observedThrough.stamp) then
    q.amountShownCents - weeklyCreditsBy diesel q (weekdayCutoff q)
  else 0
def weeklyTenBasis (diesel : Bool) (q : FuelWeek) : Option Nat := do
  guard (observedFuelWeek q)
  let last ← secondFuelCutoff q
  guard (last.stamp ≤ q.observedThrough.stamp)
  return q.installmentCents - weeklyCreditsBy diesel q last
def weeklyPenaltyRows (diesel : Bool) (q : FuelWeek) :=
  let required := q.supplierUnderPart && q.requirementImposed
  let assessed := observedFuelWeek q
  let five := weeklyFiveBasis diesel q
  let ten := (weeklyTenBasis diesel q).getD 0
  let last := secondFuelCutoff q
  let paidPart := (0 < five && five < q.amountShownCents) || (0 < ten && ten < q.installmentCents)
  [[clause (five > 0) False (Effect.instruction "Add five percent for the installment shown due and unpaid on the required Tuesday."),
    clause (five > 0) False (.cents (Merchants.nearest five 5)),
    clause (assessed && last.isSome) False (.deadline (last.getD q.saturday)),
    clause (ten > 0) False (.instruction "Add ten percent of the installment, exclusive of penalties, for nonpayment by month-end following the last taxable event."),
    clause (ten > 0) False (.cents (Procedure.penaltyTen q.installmentCents)),
    clause paidPart False (.review "Compare the remaining principal with the full installment for partial-payment penalties."),
    clause (ten > 0 && ten < q.installmentCents) False (.cents (Procedure.penaltyTen ten)),
    clause (required && (!assessed || (last.isNone && q.installmentCents > 0))) False
       (.review "Verify Saturday, last taxable event, end-of-day cutoff, payment instruments and filing date.")],
   directRow required "Apply the payment rules separately to each statutory cutoff.",
   directRow required "Personal payment must arrive before 5 p.m. that day.",
   directRow required "A later post office cancellation date on the remittance envelope makes payment late."]
def weeklyDutyRows (src : String) (diesel : Bool) (q : FuelWeek) : Plan Effect :=
  let required := q.supplierUnderPart && q.requirementImposed
  let due := weekdayCutoff q
  let defaulted := weeklyDefault diesel q
  let oil := if diesel then "diesel fuel" else "motor vehicle fuel"
  let period := q.saturday.valid && civilDay q.saturday % 7 == 5
  let missedTerms := observedFuelWeek q && weeklyReturnOnTime q &&
    (!q.includesGallonsAndRequiredInformation || q.amountShownCents != q.installmentCents)
  ⟨src,match src with
    | "60334" | "7701" =>
      [[clause (q.supplierUnderPart && q.boardDeemsNecessary) False
          (.instruction "Board may require weekly returns and payments to secure payment to the state."),
        clause required False (.instruction ("File Tuesday for the week through Saturday. Show gallons of " ++ oil ++
            " removed, entered or sold, tax due and required information. Enclose remittance payable to " ++
            agencyName (weeklyRecipient diesel) ++ ".")),
        clause (required && period) False (.deadline due),
        clause (required && period) False (.cents q.installmentCents),
        clause (required && (!period || missedTerms)) False (.review "Check the return period and required contents.")]]
    | "60335" | "7702" =>
      [directRow required ("Continue verified monthly returns under Article 1 beginning at §" ++ if diesel then "60201." else "7651.")]
    | "60336" | "7703" =>
      [directRow (defaulted || missedTerms) "The supplier license may be revoked forthwith for failing the required return or full payment under the board's terms."]
    | "60337" | "7704" =>
      [[clause defaulted False (.instruction "The entire installment is immediately due and payable."),
        clause defaulted False (.cents q.installmentCents),
        clause defaulted False (.instruction (if diesel then
          "Board must immediately assess under §60330 and collect under applicable provisions of Chapters 6 and 7 beginning at §§60201 and 60401."
          else "Board must immediately assess under §7698. Controller and Attorney General must immediately collect under applicable Chapters 5 and 6 beginning at §§7651 and 7851."))]]
    | _ => weeklyPenaltyRows diesel q⟩
def fuelJeopardyInterestRows (src : String) (diesel : Bool) (q : JeopardyBill) : Plan Effect :=
  let basis := if diesel then "60310" else "7670"
  let origins := if diesel then ["60330","60337"] else ["7698","7704"]
  let applies := q.underThisPart && origins.contains q.debt.proceeding.originalSection &&
      q.issued.any (fun day => day.valid && q.debt.asOf.valid && day.stamp ≤ q.debt.asOf.stamp)
  let start := urgentInterestFrom basis q
  let total := urgentInterest basis q
  ⟨src,[[clause applies False (.instruction ("Apply §6591.5 monthly rates including fractions, exclusive of penalties, through payment from month-end after the " ++
          (if diesel then "reporting" else "monthly") ++ " period for which each portion should have been returned.")),
         clause (applies && start.isSome) False (.deadline (start.getD q.debt.asOf)),
         clause (applies && total.isSome) False (.cents (total.getD 0)),
         clause (applies && (total.isNone || q.debt.interestInDeterminationCents > 0)) False
           (.review "Check original periods, allocations, rates and amounts already assessed.")]]⟩
def weekEndingJune (diesel : Bool) : FuelWeek :=
  ⟨true,true,true,⟨2025,6,7⟩,some ⟨2025,6,2⟩,50000,some ⟨2025,6,10⟩,50000,true,
   [⟨50000,weeklyRecipient diesel,.person ⟨2025,7,31⟩ 1020⟩],⟨2025,7,31⟩⟩
theorem personal_five_pm_and_postmark :
    let q := weekEndingJune true
    weeklyDefault true q ∧ weeklyFiveBasis true q = 50000 ∧ weeklyTenBasis true q = some 50000 ∧
    weeklyTenBasis true {q with payments := [⟨50000,.board,.cancellationOn ⟨2025,7,31⟩⟩]} = some 0 ∧
    weeklyFiveBasis true {q with payments := [⟨50000,.board,.person ⟨2025,6,10⟩ 1019⟩]} = 0 ∧
    weeklyFiveBasis false {q with payments := [⟨50000,.board,.person ⟨2025,6,10⟩ 1019⟩]} = 50000 :=
  by decide +kernel
theorem last_taxable_event_controls :
    let q := {weekEndingJune false with saturday := ⟨2025,5,3⟩,lastTaxableEvent := some ⟨2025,4,30⟩}
    secondFuelCutoff q = some ⟨2025,5,31⟩ ∧
    secondFuelCutoff {q with lastTaxableEvent := some ⟨2025,5,1⟩} = some ⟨2025,6,30⟩ ∧
    secondFuelCutoff {q with lastTaxableEvent := some ⟨2025,4,26⟩} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
