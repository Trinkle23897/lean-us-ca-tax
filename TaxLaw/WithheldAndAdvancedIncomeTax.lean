import TaxLaw.FranchiseOverpaymentRecipients
import TaxLaw.StateRemedies
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive AdvanceKind where
  | rtc18662 | rtc18666 | otherArticle5 | wages13020
  | corporate19023Paid19025 | rtc19024 | other19025 | personal19136 | uic13043 | otherEstimate | other
  deriving Repr, DecidableEq, ToJson, FromJson
def withheldInArticle5 (k : AdvanceKind) := [.rtc18662,.rtc18666,.otherArticle5].contains k
def incomeWithheld (k : AdvanceKind) := withheldInArticle5 k || k == .wages13020
def advanceEstimated (k : AdvanceKind) := k != .other && !incomeWithheld k
def estimateUnder19307 (k : AdvanceKind) :=
  [.corporate19023Paid19025,.rtc19024,.personal19136].contains k
def estimateUnder19002 (k : AdvanceKind) :=
  [.corporate19023Paid19025,.other19025,.personal19136,.uic13043].contains k
inductive GroupFiler where
  | recipient | partnership | llcClassifiedAsPartnership | sCorporation | otherEntity | alien18537
  deriving Repr, DecidableEq, ToJson, FromJson
structure IncomeAdvance where
  kind : AdvanceKind
  taxableYear : Nat
  paidOrWithheld : Date
  creditedCents : Nat
  shownOnReturn : Bool
  deriving Repr, ToJson, FromJson
structure IncomeAdvances where
  part : Nat
  taxableYear : Nat
  unextendedDue : Date
  filedOn : Option Date
  filer : GroupFiler
  section18535GroupReturn : Bool
  agentForElectingNonresidents : Bool
  advances : List IncomeAdvance
  refundableCreditsIncludingDependentCare : Nat
  taxAgainstWhichAllowed : Nat
  otherPaymentsCents : Nat
  followingEstimateYear : Nat
  electedForEstimatesCents : Nat
  repeatedOnEstimatedReturn : Bool
  deriving Repr, ToJson, FromJson
def groupAgent (q : IncomeAdvances) :=
  q.section18535GroupReturn && q.agentForElectingNonresidents &&
   [.partnership,.llcClassifiedAsPartnership,.sCorporation].contains q.filer
def receiptsOfFiler (q : IncomeAdvances) (a : IncomeAdvance) :=
  a.taxableYear == q.taxableYear && a.paidOrWithheld.valid &&
    (!q.section18535GroupReturn || (groupAgent q && a.kind != .wages13020))
def advancesTotal (q : IncomeAdvances) (keep : IncomeAdvance → Bool) :=
  ((q.advances.filter (fun a => receiptsOfFiler q a && keep a)).map (·.creditedCents)).sum
def creditedWithholding (q : IncomeAdvances) := advancesTotal q (fun a => incomeWithheld a.kind)
def estimatedSum (q : IncomeAdvances) := advancesTotal q (fun a => advanceEstimated a.kind)
def statePersonalExcess (q : IncomeAdvances) :=
  if q.part == 10 then creditedWithholding q + q.refundableCreditsIncludingDependentCare - q.taxAgainstWhichAllowed else 0
def originalOverpayment (q : IncomeAdvances) :=
  creditedWithholding q + q.refundableCreditsIncludingDependentCare + estimatedSum q +
    q.otherPaymentsCents - q.taxAgainstWhichAllowed
def nextIncomeEstimate (q : IncomeAdvances) :=
  (q.part == 10 || q.part == 11) && q.followingEstimateYear == q.taxableYear+1
def carriedIncomeAdvance (q : IncomeAdvances) :=
  if nextIncomeEstimate q then min (originalOverpayment q) q.electedForEstimatesCents else 0
def deemedReturnExcess (q : IncomeAdvances) :=
  let amount := advancesTotal q (fun a => a.shownOnReturn && (incomeWithheld a.kind || estimateUnder19307 a.kind))
  amount - q.taxAgainstWhichAllowed
def implicitIncomeRefund (q : IncomeAdvances) :=
  (q.part == 10 || q.part == 11) && q.unextendedDue.valid && q.filedOn.any Date.valid &&
    Remedy.implicitClaim ⟨q.unextendedDue,q.filedOn,q.unextendedDue,0,[],0,0⟩ (deemedReturnExcess q)
def deemedEarlyPayment (actual prescribed : Date) : Option Date :=
  if actual.valid && prescribed.valid then some (Remedy.laterDate actual prescribed) else none
def electionRow (q : IncomeAdvances) :=
  let applied := carriedIncomeAdvance q
  [clause (applied > 0) False (Effect.instruction "Treat the elected amount as payment of next year's estimated tax, whether or not repeated. Bar a claim for that portion in the originating year."),
   clause (applied > 0) False (.cents applied),
   clause (nextIncomeEstimate q && q.electedForEstimatesCents > originalOverpayment q) False
      (.review "Reconcile the election to the available overpayment.")]
def incomeAdvanceRows (src : String) (q : IncomeAdvances) : Plan Effect :=
  let due := q.unextendedDue
  let year := q.part == 10 || q.part == 11
  let held := creditedWithholding q
  let estimate := estimatedSum q
  let paid19002 := advancesTotal q (fun a => estimateUnder19002 a.kind)
  let hasHeld := year && held > 0
  let asGroup := groupAgent q
  let early := q.filedOn.any (fun d => d.valid && d.stamp < due.stamp)
  let paidEarly := advancesTotal q (fun a => incomeWithheld a.kind && a.paidOrWithheld.stamp < due.stamp)
  let filing := implicitIncomeRefund q
  let amount (active : Bool) (n : Nat) (message : String) :=
     [clause active False (Effect.instruction message),clause active False (.cents n)]
  let date (active : Bool) (message : String) :=
     [clause active False (Effect.instruction message),clause (active && due.valid) False (.deadline due)]
  let rows :=
    if src == "19002" then
      [amount (hasHeld && !asGroup) held "Attribute Article 5 and UIC §13020 withholding to the recipient in the year of the credited income.",
       amount (hasHeld && asGroup) held "Attribute Article 5 withholding to the entity on its §18535 group return.",
       date hasHeld "For §19306 treat withholding as paid on the unextended Article 1 or 2 return due date.",
       date (year && paid19002 > 0) "For §§19306 and 19340 treat the listed estimates as paid on the unextended return due date.",
       directRow hasHeld "Apply the special early filing and payment rules for withholding despite subdivisions (b) and (c).",
       date (hasHeld && early) "Return filed early is deemed filed on its due date.",
       date (hasHeld && paidEarly > 0) "Early payment is deemed made on the return due date.",
       electionRow q,
       amount (hasHeld && q.taxableYear ≥ 2021 && q.filer == .alien18537) held "Credit the nonresident alien electing a §18537 group return for the income year."]
    else if src == "19007" then
      [amount (year && estimate > 0) estimate "An estimated payment or installment is payment on account of this taxable year's Part 10 or 11 taxes."]
    else if src == "19307" then
      [amount filing (deemedReturnExcess q) "Return filed within four years shows excess of qualifying withholding or estimates greater than $1. Treat as a refund claim, subject to any next-year election." ++
       directRow q.filedOn.isNone "Withholding and estimate refunds require a return for their credit year." ++
       amount (filing && carriedIncomeAdvance q > 0) (min (deemedReturnExcess q) (originalOverpayment q-carriedIncomeAdvance q))
          "Remaining ceiling on the deemed claim after crediting the next year's estimates."]
    else if src == "19354" then
      [amount (statePersonalExcess q > 0) (statePersonalExcess q) "Part 10 withholding and refundable credits including §17052.6 exceed the tax. Treat excess as overpayment."]
    else if src == "19362" then
      [amount (year && q.taxableYear < q.followingEstimateYear && originalOverpayment q > 0)
        (originalOverpayment q) "FTB may regulate credit of a taxpayer- or FTB-determined prior year overpayment against estimates."]
    else if src == "19363" then
      [date (year && estimate > 0) "FTB credits or refunds excess estimates under this article. Deem estimated tax paid on the unextended return due date."]
    else [electionRow q]
  ⟨src,rows⟩
def incomeAdvanceExample : IncomeAdvances :=
  ⟨10,2025,⟨2026,4,15⟩,some ⟨2026,4,14⟩,.recipient,false,false,
    [⟨.rtc18662,2025,⟨2025,4,4⟩,99000,true⟩,⟨.personal19136,2025,⟨2026,1,15⟩,1101,true⟩,
     ⟨.rtc18662,2024,⟨2024,3,1⟩,14000,true⟩],2800,100000,0,2026,500,false⟩
theorem election_survives_omission (q : IncomeAdvances) :
    carriedIncomeAdvance {q with repeatedOnEstimatedReturn := false} =
    carriedIncomeAdvance {q with repeatedOnEstimatedReturn := true} := rfl
theorem distinction_between_credit_and_claim :
    let q := incomeAdvanceExample
    statePersonalExcess q = 1800 ∧ deemedReturnExcess q = 101 ∧ implicitIncomeRefund q ∧
    !implicitIncomeRefund {q with taxAgainstWhichAllowed := 100001} ∧ carriedIncomeAdvance q = 500 ∧
    originalOverpayment q = 2901 ∧ carriedIncomeAdvance {q with followingEstimateYear := 2027} = 0 :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
