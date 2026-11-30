import TaxLaw.PenaltiesOnFilingDemand
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive TenderedTax where
  | paid (effective : Date) (cents : Nat)
  | checkOrOrder (tender : Date) (cents : Nat) (paidOnPresentment : Bool)
  deriving Repr, ToJson, FromJson
def TenderedTax.effective : TenderedTax → Date
  | .paid d _ | .checkOrOrder d .. => d
def TenderedTax.settled : TenderedTax → Nat
  | .paid _ amount | .checkOrOrder _ amount true => amount
  | .checkOrOrder .. => 0
inductive TimelinessClass where
  | individual | fiduciary | corporation | commencingCorporation | other
  deriving Repr, DecidableEq, ToJson, FromJson
-- Each deadline is the legally effective calendar date. A filing
-- extension alone goes into lastFiling, never lastPayment.
structure TimelinessLedger where
  taxpayer : TimelinessClass
  taxYear : Nat
  asOf : Date
  originalFilingDue : Date
  lastFiling : Date
  lastPayment : Date
  actualFiled : Option Date
  shownTaxCents : Nat
  requiredTaxCents : Nat
  creditsCents : Nat
  payments : List TenderedTax
  deriving Repr, ToJson, FromJson
def timedPayments (q : TimelinessLedger) (day : Date) :=
  let through := min day.stamp q.asOf.stamp
  (q.payments.map (fun p => if p.effective.stamp ≤ through then p.settled else 0)).sum
def completeTimelinessDates (q : TimelinessLedger) :=
  [q.asOf,q.originalFilingDue,q.lastFiling,q.lastPayment].all Date.valid &&
    q.originalFilingDue.stamp ≤ q.lastFiling.stamp && q.actualFiled.all Date.valid &&
    q.payments.all (fun p => p.effective.valid)
def observedFiling (q : TimelinessLedger) := Procedure.earlier q.asOf q.actualFiled
def missedFinalFiling (q : TimelinessLedger) := decide ((observedFiling q).stamp > q.lastFiling.stamp)
def individuallySubjectToFloor (q : TimelinessLedger) :=
  q.taxpayer == .individual || q.taxpayer == .fiduciary
structure FederalFilingCause where
  taxYear : Nat
  required6012 : Bool
  lastFiling : Date
  filed : Option Date
  basedOnFinalFederalDetermination : Bool
  determinationOfNo6651a1Penalty : Bool
  dueToReasonableCause : Bool
  notWillfulNeglect : Bool
  ftbEstablishedAbsenceOfCauseByPreponderance : Bool
  ftbEstablishedWillfulNeglectByPreponderance : Bool
  deriving Repr, ToJson, FromJson
def bothFiledLate (t : TimelinessLedger) (u : FederalFilingCause) :=
  t.taxYear == u.taxYear && missedFinalFiling t && u.required6012 && u.lastFiling.valid &&
    u.filed.all Date.valid && (Procedure.earlier t.asOf u.filed).stamp > u.lastFiling.stamp
def federalNoNeglect (u : FederalFilingCause) :=
  u.determinationOfNo6651a1Penalty && u.dueToReasonableCause && u.notWillfulNeglect
def federalReliefRebutted (u : FederalFilingCause) :=
  u.ftbEstablishedAbsenceOfCauseByPreponderance || u.ftbEstablishedWillfulNeglectByPreponderance
def presumedFailureExcused (t : TimelinessLedger) (u : FederalFilingCause) :=
  Additions.presumedRelief (bothFiledLate t u) u.basedOnFinalFederalDetermination
     (federalNoNeglect u) (federalReliefRebutted u)
structure NonfilingCharge where
  account : TimelinessLedger
  returnRequiredUnderPart : Bool
  estimatedTaxFailure19025Or19136 : Bool
  commencingAccruableCents : Nat
  reasonableCause : Bool
  willfulNeglect : Bool
  fraudulent : Bool
  federal : Option FederalFilingCause
  deriving Repr, ToJson, FromJson
def nonfilingBase (q : NonfilingCharge) :=
  let t := q.account
  let gross := if t.taxpayer == .commencingCorporation then q.commencingAccruableCents else t.requiredTaxCents
  gross - t.creditsCents - timedPayments t t.lastPayment
def failureExcused (q : NonfilingCharge) :=
  (q.reasonableCause && !q.willfulNeglect) || q.federal.any (presumedFailureExcused q.account)
def delinquentFiling (q : NonfilingCharge) :=
  q.returnRequiredUnderPart && !q.estimatedTaxFailure19025Or19136 && missedFinalFiling q.account
def statutoryFileFloor (q : NonfilingCharge) :=
  let t := q.account
  if individuallySubjectToFloor t && (observedFiling t).stamp > (plusDays 60 t.lastFiling).stamp
  then min 13500 (nonfilingBase q) else 0
def filePenaltyBP (q : NonfilingCharge) :=
  let months := Additions.partMonths q.account.originalFilingDue (observedFiling q.account)
  (if q.fraudulent then 1500 else 500) * min 5 months
def filePenaltyAmount (q : NonfilingCharge) : Option Nat := do
  guard (completeTimelinessDates q.account && q.federal.all (fun u => u.lastFiling.valid && u.filed.all Date.valid))
  if !delinquentFiling q then return 0
  guard (!(q.fraudulent && failureExcused q))
  if failureExcused q then return 0
  return max (statutoryFileFloor q) ((nonfilingBase q * filePenaltyBP q + 5000)/10000)
theorem filing_rate_caps (q : NonfilingCharge) :
    filePenaltyBP q ≤ if q.fraudulent then 7500 else 2500 := by
  simp only [filePenaltyBP]
  split <;> omega
def nonfilingRows (src : String) (q : NonfilingCharge) : Plan Effect :=
  let t := q.account
  let amount := filePenaltyAmount q
  let charged := amount.any (· > 0)
  let base := nonfilingBase q
  let floor := statutoryFileFloor q
  let fraud := charged && q.fraudulent
  let late := delinquentFiling q
  let both (f : FederalFilingCause → Bool) := late && q.federal.any (fun u => bothFiledLate t u && f u)
  ⟨src,[
    [clause amount.isSome False (.cents (amount.getD 0)),
     clause charged False (.rate (filePenaltyBP q) 1),
     clause charged False (.instruction "Compute monthly or fractional delinquency from the original filing due date. The penalty is payable on notice and demand."),
     clause (charged && t.taxpayer == .commencingCorporation) False (.instruction "Use all tax accruable on the due date."),
     clause amount.isNone False (.review "Check effective due dates, actual filing and any conflicting cause or fraud findings.")],
    [clause (charged && floor > 0) False (.cents floor),
     clause (charged && individuallySubjectToFloor t && t.originalFilingDue != t.lastFiling &&
       (amount.getD 0) < min 13500 base) False
       (.review "Confirm the extension survived the late filing for the 60-day minimum. FTB's public guidance uses the small-balance floor after a missed extended due date.")],
    [clause (late && amount.isSome) False (.cents base)],
    directRow fraud "Use the fraudulent nonfiling rates.",
    [clause fraud False (.rate 1500 1)],
    [clause fraud False (.rate 7500 1)],
    directRow q.estimatedTaxFailure19025Or19136 "Exclude this failure to pay estimated tax.",
    directRow (late && q.federal.any (presumedFailureExcused t)) "Presume the filing penalty inapplicable.",
    directRow (both (fun _ => true)) "Both required returns for this taxable year missed their respective extended deadlines.",
    directRow (both (·.basedOnFinalFederalDetermination)) "The proposed state deficiency rests on a final federal determination.",
    directRow (both federalNoNeglect) "The federal failure-to-file determination finds reasonable cause without willful neglect.",
    directRow (both (fun u => u.basedOnFinalFederalDetermination && federalNoNeglect u && federalReliefRebutted u))
       "FTB rebutted the presumption by a preponderance as to California reasonable cause or willful neglect."]⟩
def smallIncomeFailure : NonfilingCharge :=
  let t : TimelinessLedger := ⟨.individual,2024,⟨2026,1,2⟩,⟨2025,4,15⟩,⟨2025,10,15⟩,⟨2025,4,15⟩,
    some ⟨2025,12,15⟩,40000,40000,0,[.checkOrOrder ⟨2025,4,15⟩ 36000 false]⟩
  ⟨t,true,false,0,false,false,false,none⟩
theorem file_floor_and_federal_determination :
    let q := smallIncomeFailure
    let cause := FederalFilingCause.mk 2024 true ⟨2025,10,15⟩ none true true true true false false
    filePenaltyAmount q = some 13500 ∧
    filePenaltyAmount {q with account := {q.account with actualFiled := some ⟨2025,12,14⟩}} = some 10000 ∧
    filePenaltyAmount {q with fraudulent := true} = some 30000 ∧
    filePenaltyAmount {q with federal := some cause} = some 0 ∧
    filePenaltyAmount {q with federal := some {cause with ftbEstablishedAbsenceOfCauseByPreponderance := true}} =
      some 13500 := by decide +kernel
end TaxLaw.StateProcedureLaw
