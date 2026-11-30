import TaxLaw.WithheldAndAdvancedIncomeTax
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive ReturnDuty where
  | individualPart10 | corporatePart11 | withholdingArticle5 | wageWithholdingUIC13020 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure IncomeEventDate where
  returnDuty : ReturnDuty
  periodEnding : Date
  statutoryDueIgnoringExtensions : Date
  actualFiled : Option Date
  paymentPrescribed : Date
  actualPayment : Date
  timingSection : Nat
  deriving Repr, ToJson, FromJson
def withholdingReturn (k : ReturnDuty) := k == .withholdingArticle5 || k == .wageWithholdingUIC13020
def assessedFilingDate (q : IncomeEventDate) : Option Date := do
  guard (q.returnDuty != .other && q.periodEnding.valid && [19057,19058,19065].contains q.timingSection)
  let d ← q.actualFiled
  deemedEarlyPayment d (if withholdingReturn q.returnDuty then ⟨q.periodEnding.year+1,4,15⟩
    else q.statutoryDueIgnoringExtensions)
def earlyIncomeDateRows (src : String) (q : IncomeEventDate) : Plan Effect :=
  let withholding := withholdingReturn q.returnDuty
  let filed := assessedFilingDate q
  let paid := deemedEarlyPayment q.actualPayment q.paymentPrescribed
  let source := q.timingSection
  let date (active : Bool) (d : Option Date) (message : String) :=
     [clause (active && d.isSome) False (Effect.instruction message),
      clause (active && d.isSome) False (.deadline (d.getD q.statutoryDueIgnoringExtensions))]
  let rows := if src == "19066" then
      [date (!withholding) filed "For §§19057, 19058 and 19065, use at least the unextended Part 10 or 11 return date." ++
       date (source == 19306) paid "For §19306 count early payment on the prescribed last day for payment.",
       date withholding filed "Special filing floor for Article 5 and UIC §13020 returns is April 15 following the year the period ended."]
    else [date ([19340,19341,19363,19391].contains source) paid
      "Apply the §19066 payment floor to this section, subject to special deemed dates including §19363."]
  ⟨src,rows⟩
def sampleWithholdingDates (provision : Nat) : IncomeEventDate :=
  ⟨.wageWithholdingUIC13020,⟨2025,6,30⟩,⟨2025,7,31⟩,some ⟨2025,7,8⟩,⟨2025,7,31⟩,⟨2025,7,7⟩,provision⟩
theorem early_date_withholding_floor :
    let q := sampleWithholdingDates 19065
    assessedFilingDate q = some ⟨2026,4,15⟩ ∧
    assessedFilingDate {q with returnDuty := .corporatePart11} = some ⟨2025,7,31⟩ ∧
    assessedFilingDate {q with actualFiled := some ⟨2026,4,16⟩} = some ⟨2026,4,16⟩ :=
   by decide +kernel

inductive AdvanceRefundOffice where
  | ftb | employmentDevelopment | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AdvancePayee where
  | employer | withholdingAgent | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ReturnedAdvance where
  kind : AdvanceKind
  office : AdvanceRefundOffice
  recipient : AdvancePayee
  taxOverpaidCents : Nat
  excessActuallyDeductedCents : Nat
  alreadyRefundedCents : Nat
  deriving Repr, ToJson, FromJson
def coveredSourceWithholding (q : ReturnedAdvance) := q.kind == .rtc18662 || q.kind == .rtc18666
def agentRefundCap (q : ReturnedAdvance) : Option Nat :=
  if coveredSourceWithholding q && q.recipient != .other && q.excessActuallyDeductedCents ≤ q.taxOverpaidCents
  then some (q.taxOverpaidCents - q.excessActuallyDeductedCents) else none
def leavesReturnOpen (q : ReturnedAdvance) :=
  q.alreadyRefundedCents > 0 &&
  ((q.office == .ftb && (coveredSourceWithholding q || q.kind == .personal19136)) ||
   (q.office == .employmentDevelopment && q.kind == .wages13020 && q.recipient == .employer))
def returnedAdvanceRows (src : String) (q : ReturnedAdvance) : Plan Effect :=
  let cap := agentRefundCap q
  let row := if src == "19355" then
    directRow (leavesReturnOpen q) "The agency refund leaves the correctness of the taxpayer's return undetermined."
  else [clause (coveredSourceWithholding q && q.taxOverpaidCents > 0) False
        (.instruction "No interest on this overpayment. Credit or refund to the employer or withholding agent only the portion not deducted and withheld."),
        clause cap.isSome False (.cents (cap.getD 0)),
        clause (coveredSourceWithholding q && q.excessActuallyDeductedCents > q.taxOverpaidCents) False
          (.review "Identify the amount actually withheld from this overpayment.") ]
  ⟨src,[row]⟩
def returnedWithholding : ReturnedAdvance := ⟨.rtc18666,.ftb,.withholdingAgent,89000,31000,58000⟩
theorem payee_refund_and_preclusion :
    agentRefundCap returnedWithholding = some 58000 ∧ leavesReturnOpen returnedWithholding ∧
    agentRefundCap {returnedWithholding with excessActuallyDeductedCents := 89000} = some 0 ∧
    !leavesReturnOpen {returnedWithholding with office := .employmentDevelopment,kind := .wages13020} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
