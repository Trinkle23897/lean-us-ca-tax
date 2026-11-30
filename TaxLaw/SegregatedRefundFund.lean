import TaxLaw.DistrictRollbackCredit
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ReserveDeposit where
  onDate : Date
  originalCents : Nat
  usedTimelyOrAlreadyReturnedCents : Nat
  deriving Repr, ToJson, FromJson
def leftInReserve (x : ReserveDeposit) := x.originalCents-x.usedTimelyOrAlreadyReturnedCents
structure DistrictImpound where
  levy : ChallengedLevy
  asOf : Date
  collectedBeforeImpoundCents : Nat
  interestEarnedCents : Nat
  validPriorUnpaidClaimsAuditedCents : Nat
  approvedReserveAtDepositCents : Option Nat
  reserve : List ReserveDeposit
  actualReasonableFinanceApprovedCostsCents : Nat
  paidLaterClaimsCents : Nat
  replacedLostTaxesCents : Nat
  otherCourtOrderedFeesAndCostsPaidCents : Nat
  refundProcessComplete : Bool
  savingPreviouslyFiledUnpaidClaim : Option Date
  laterClaimFiledOn : Option Date
  noticeOfClaimActionMailed : Bool
  deriving Repr, ToJson, FromJson
def impoundedMoney (x : DistrictImpound) :=
  x.collectedBeforeImpoundCents+x.interestEarnedCents
def impoundStart (x : DistrictImpound) :=
  x.levy.depositedAndHeldByBoardOn.getD firstImpoundActDay
def impoundOpen (x : DistrictImpound) :=
  chapterFourAccount x.levy && x.asOf.valid && civilDay firstImpoundActDay ≤ civilDay x.asOf &&
    civilDay (impoundStart x) ≤ civilDay x.asOf &&
    x.levy.finalNonappealableOn.any (fun t => civilDay t ≤ civilDay x.asOf)
def reserveEndsOn (x : DistrictImpound) := Procedure.months (impoundStart x) 120
def postActPool (x : DistrictImpound) : Option Nat := do
  let reserved ← x.approvedReserveAtDepositCents
  let total := impoundedMoney x
  let first := x.validPriorUnpaidClaimsAuditedCents+reserved
  if first > total then none else some (total-first)
def impoundReversion (x : DistrictImpound) : Option Nat := do
  let pool ← postActPool x
  let charged := x.actualReasonableFinanceApprovedCostsCents + x.paidLaterClaimsCents +
      x.replacedLostTaxesCents + x.otherCourtOrderedFeesAndCostsPaidCents
  if charged > pool then none else some (pool-charged)
def postImpoundReceipts (x : DistrictImpound) :=
  ((x.reserve.filter (fun t => civilDay (impoundStart x) < civilDay t.onDate)).map
    ReserveDeposit.originalCents).sum
def totalReserveLeft (x : DistrictImpound) := (x.reserve.map leftInReserve).sum
def validReserveDeposits (x : DistrictImpound) :=
  x.approvedReserveAtDepositCents ==
      some (((x.reserve.filter (fun t => t.onDate == impoundStart x)).map ReserveDeposit.originalCents).sum) &&
    x.reserve.all (fun t => t.onDate.valid && civilDay (impoundStart x) ≤ civilDay t.onDate &&
      civilDay t.onDate ≤ civilDay x.asOf && civilDay t.onDate < civilDay (reserveEndsOn x) &&
      t.usedTimelyOrAlreadyReturnedCents ≤ t.originalCents)
def annualReserveReversion (x : DistrictImpound) :=
  let through := min (civilDay x.asOf) (civilDay (reserveEndsOn x))
  let matured := x.reserve.filter fun t =>
    civilDay (Procedure.months t.onDate 12) ≤ through
  (matured.map leftInReserve).sum
def closingReserveReversion (x : DistrictImpound) :=
  if civilDay (reserveEndsOn x) ≤ civilDay x.asOf
    then totalReserveLeft x - annualReserveReversion x else 0
def refundPoolRows (key : String) (x : DistrictImpound) : Plan RegionalEffect :=
  let active := impoundOpen x
  let before := postActPool x
  let known := active && before.isSome
  let fees := x.actualReasonableFinanceApprovedCostsCents
  ⟨key,[
    [clause known False (.cents (before.getD 0)),
     clause known False (.instruction "Refund pool equals impounded revenues plus earnings after valid earlier claims and the approved reserve."),
     clause (active && !known) False (.review "Verify sufficiency for earlier claims and approved reserve.")],
    [clause active False (.instruction "May pay Finance-approved actual reasonable administration costs before paying claims."),
     clause (known && fees ≤ before.getD 0) False (.cents (before.getD 0-fees)),
     clause (known && fees > before.getD 0) False (.review "Approved costs exceed the refund pool.")]]⟩
def impoundAdministrationRows (key : String) (x : DistrictImpound) : Plan RegionalEffect :=
  let active := impoundOpen x
  let t := x.levy
  let window := chapterFourWindow t
  let decision := unconstitutionalCountyTax t
  let earlier := active && x.savingPreviouslyFiledUnpaidClaim.any
     (fun d => d.valid && civilDay d < civilDay firstImpoundActDay)
  let timely := earlier || x.laterClaimFiledOn.any (fun d =>
    d.valid && civilDay (Local.openClaims window) ≤ civilDay d &&
      civilDay d ≤ civilDay (Local.lastFile window))
  let reserved := active && validReserveDeposits x
  let reversion := impoundReversion x
  let suit := canSueAfterSilence t
  ⟨key,[
    regionalRow active "Board administers refunds and reimbursements of impounded unconstitutional tax.",
    regionalRow active "Chapter 4 supplies the exclusive refund and reimbursement remedies.",
    regionalRow earlier "Pay purchasers on pre-act unpaid claims whether filed by the purchaser or retailer. No refiling.",
    [clause active False (.deadline (Local.lastFile window)),
     clause active False (.instruction "For impound claims apply §7277(b)(3)(B) instead of §6902.")],
    [clause decision False (.deadline (California.Statute.plusDays 10 window.finalXIIIA4UnconstitutionalNonappealable)),
     clause decision False (.instruction "Court orders entity to pay impounded revenues. Board immediately segregates them in the Retail Sales Tax Fund.")],
    regionalAmount active x.validPriorUnpaidClaimsAuditedCents ++ regionalRow active
      "Pay all valid pre-act claims in full as verified by Board records audit.",
    [clause active False (.instruction "Set the reserve with Finance approval for post-act audit assessments."),
     clause (active && x.approvedReserveAtDepositCents.isSome) False
       (.cents (x.approvedReserveAtDepositCents.getD 0)),
     clause (active && !reserved) False (.review "Verify reserve funding, dates and each deposit's prior payment history.")],
    regionalAmount reserved (postImpoundReceipts x) ++ regionalRow active
      "Place later receipts of the unconstitutional tax in the reserve.",
    [clause active False (.deadline (reserveEndsOn x))],
    regionalAmount reserved (annualReserveReversion x) ++ regionalRow active
      "Pay other refunds within 12 months of each deposit and transmit unused amounts to the county general fund.",
    regionalAmount reserved (closingReserveReversion x) ++ regionalRow active
      "At the ten-year termination transmit any further residual reserve to the county general fund.",
    regionalRow active "Pay valid post-act claims under §7277.",
    regionalAmount active x.actualReasonableFinanceApprovedCostsCents,
    regionalAmount active x.replacedLostTaxesCents ++ regionalRow active
      "Reimburse §7276 losses using historical estimates if necessary. Preserve amount and timing of revenues, security arrangements, trustee transfers and existing pledges.",
    [clause (active && x.refundProcessComplete && reversion.isSome) False (.cents (reversion.getD 0)),
     clause (active && x.refundProcessComplete) False (.instruction "Transmit nonreserved and unused remainder to the county general fund."),
     clause (active && reversion.isNone) False (.review "Reconcile the earmarks with the impound balance.")],
    [clause active False (.begins (Local.qNext (Local.lastFile window))),
     clause active False (.begins suit),
     clause (active && timely && !x.noticeOfClaimActionMailed && civilDay suit ≤ civilDay x.asOf)
       False (.instruction "May treat the claim as disallowed under §6934 and sue on its grounds before notice, subject to Article 2 beginning with §6931.")]]⟩
def reserveCase : DistrictImpound :=
  ⟨unconstitutionalExample,⟨2034,12,16⟩,7000000,500000,0,some 170000,
    [⟨⟨2024,12,16⟩,170000,170000⟩,⟨⟨2033,10,3⟩,17000,7000⟩,⟨⟨2034,4,20⟩,18000,3000⟩],
    1250000,3500000,1100000,80000,true,none,some ⟨2025,12,31⟩,false⟩
theorem reserve_reversions_do_not_overlap :
    validReserveDeposits reserveCase ∧ annualReserveReversion reserveCase = 10000 ∧
    closingReserveReversion reserveCase = 15000 ∧ impoundReversion reserveCase = some 1400000 ∧
    closingReserveReversion {reserveCase with asOf := ⟨2034,12,15⟩} = 0 ∧
    closingReserveReversion {reserveCase with asOf := ⟨2036,1,1⟩} = 15000 := by decide +kernel
end TaxLaw.StateProcedureLaw
