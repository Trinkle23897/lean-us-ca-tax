import TaxLaw.RegionalAgencyRights
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive RefundFinancing where
  | ordinary | offsetFund | section53550 | otherLawful
  deriving Repr, DecidableEq, ToJson, FromJson
structure AerospaceRepayment where
  method : RefundFinancing
  part16AgencyWithAdministrationContract : Bool
  pastDeductionsBeforeSep22_1992Cents : List Nat
  presentOrFutureClaimsCents : List Nat
  pooledInvestmentPPM : Nat
  ratePaidOnStateBorrowingsPPM : Option Nat
  establishedTenYearInterestCents : Option Nat
  deriving Repr, ToJson, FromJson
structure LocalRefundOffset where
  recipient : AllocatingAgency
  deduction : Local.Deduction
  aerospace : Option AerospaceRepayment
  deriving Repr, ToJson, FromJson
def aerospaceSpecial (x : LocalRefundOffset) :=
  x.aerospace.any fun z => z.method != .ordinary &&
    (burnsAgency x.recipient || z.part16AgencyWithAdministrationContract)
def aerospaceAmount (x : AerospaceRepayment) :=
  x.pastDeductionsBeforeSep22_1992Cents.sum + x.presentOrFutureClaimsCents.sum
def aerospaceBorrowingRate (x : AerospaceRepayment) :=
  min x.pooledInvestmentPPM (x.ratePaidOnStateBorrowingsPPM.getD x.pooledInvestmentPPM)
def aerospaceRepaymentRows (x : LocalRefundOffset) : List (List (Norm RegionalEffect)) :=
  let z := x.aerospace.getD ⟨.ordinary,false,[],[],0,none,none⟩
  let agency := burnsAgency x.recipient || z.part16AgencyWithAdministrationContract
  let caseRefund := x.aerospace.isSome && agency
  let special := aerospaceSpecial x
  let funded := special && z.method == .offsetFund
  let principal := aerospaceAmount z
  [regionalRow caseRefund "Agency may elect the special procedure for Aerospace refunds of any period.",
   regionalRow agency "Local agency for the Aerospace provision.",
   regionalAmount special principal,
   regionalRow special "Aggregate all Aerospace claims by affected agency.",
   regionalRow funded "Pay these refunds through the Local Sales Tax Offset Fund.",
   regionalAmount funded z.presentOrFutureClaimsCents.sum,
   regionalAmount funded z.pastDeductionsBeforeSep22_1992Cents.sum,
   [clause funded False (.instruction "Continuously appropriate funds regardless of fiscal year. Treasurer may arrange borrowing at the pooled rate. Deduct equal quarterly payments including interest before transmittals for ten years."),
    clause funded False (.percent (aerospaceBorrowingRate z) 10000),
    clause (funded && z.establishedTenYearInterestCents.isSome) False
       (regionalMoney (((principal + z.establishedTenYearInterestCents.getD 0 : Nat) : Rat)/40)),
    clause (funded && z.establishedTenYearInterestCents.isNone) False
       (.review "Establish interest over the ten-year repayment schedule at the capped rate.")],
   regionalRow caseRefund "Agency may choose a lawful method of fulfilling the obligation.",
   regionalRow funded "Agency chose the offset program.",
   regionalRow (special && z.method == .section53550) "Use Government Code §53550 debt funding or refunding.",
   regionalRow (special && z.method == .otherLawful) "Use the agency's other lawful method.",
   regionalRow caseRefund "Notify the Board of the repayment method chosen."]
def ordinaryOffsetRows (key : String) (district : Bool) (x : LocalRefundOffset) : Plan RegionalEffect :=
  let q := x.deduction
  let agency := if district then x.recipient == .district else burnsAgency x.recipient
  let applies := agency && q.ordinaryProgram && !aerospaceSpecial x &&
      q.removed.valid && !q.requested.any (fun t => !t.valid)
  let outcome := Local.offset q
  let excess := applies && outcome.availableFifthCents > 0
  let transmit := applies && outcome.retransmitFifthCents > 0
  let offset := (outcome.availableFifthCents : Rat)/5
  let definitions := regionalRow agency "Calendar-quarter taxes and single-taxpayer refund deductions."
  let afterDefinitions := [
    regionalAmount applies q.quarterlyTaxesCents,regionalAmount applies q.agencyShareRefundOneTaxpayerCents,
    [clause applies False (regionalMoney offset)],
    [clause excess q.harmsRecipientOrOtherRemittance
       (RegionalEffect.instruction "Local government may seek retransmittal of the offset amount.")],
    [clause excess False (.deadline (Procedure.months q.removed 3)),
     clause (excess && Local.timelyOffset q) False (.instruction "Request made within three months.")],
    [clause transmit False (regionalMoney offset),
     clause transmit False (.instruction "Add the offset to periodic transfers as promptly as feasible.")],
    [clause (transmit && Local.quartersOK q) False (.quarters q.boardQuarters),
     clause (transmit && Local.quartersOK q) False (regionalMoney (offset / q.boardQuarters)),
     clause (transmit && !Local.quartersOK q) False
       (.review "Board must recoup the full offset pro rata over two to eight calendar quarters.")],
    regionalRow (excess && q.harmsRecipientOrOtherRemittance)
      "Do not reduce or delay the taxpayer refund or other agencies' periodic remittances."]
  if district then ⟨key,definitions :: afterDefinitions⟩
  else ⟨key,definitions :: regionalRow agency "Local agency for ordinary refunds." ::
    (afterDefinitions ++ aerospaceRepaymentRows x)⟩

def offsetCase (district : Bool) : LocalRefundOffset :=
  ⟨if district then .district else .county,Local.requestedDay 18 false,none⟩
def aerospaceCase : LocalRefundOffset :=
  ⟨.district,{Local.requestedDay 18 false with ordinaryProgram := false},
    some ⟨.offsetFund,true,[800000],[1400000,1000000],60000,some 45000,some 800000⟩⟩
theorem ordinary_refund_is_above_both (x : LocalRefundOffset) :
    (Local.offset x.deduction).availableFifthCents > 0 ↔
      x.deduction.agencyShareRefundOneTaxpayerCents > 5000000 ∧
        5*x.deduction.agencyShareRefundOneTaxpayerCents > x.deduction.quarterlyTaxesCents := by
  simp only [Local.offset]
  split <;> exact Local.hurdle _
theorem offset_portion_and_interest :
    claimAt (decidePlan (ordinaryOffsetRows "7271.1" true (offsetCase true))) 7 1 =
        some (.enacted (.cents 750000)) ∧
    claimAt (decidePlan (ordinaryOffsetRows "7204.1" false aerospaceCase)) 17 1 =
        some (.enacted (.percent 45000 10000)) ∧
    claimAt (decidePlan (ordinaryOffsetRows "7204.1" false aerospaceCase)) 17 2 =
        some (.enacted (.cents 100000)) := by decide +kernel
end TaxLaw.StateProcedureLaw
