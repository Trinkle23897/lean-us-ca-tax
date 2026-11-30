import TaxLaw.DispositionToASpouse

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Succession (QEvent QTax)
open California (Date)

/-- One QDOT event. Prior taxable amounts aggregate all of the first
decedent's QDOTs. Hardship and income refer to amounts already so classified.
Tax paid from corpus must include any further tax-on-tax. -/
structure DomesticTrustAccount where
  estate : TransferBase
  property : SpousalProperty
  event : QEvent
  occurred : Date
  amount : Nat
  paidByTrust : Nat := 0
  priorTaxable : Nat := 0
  trusts : Nat := 1
  executorNamesOne : Bool := false
  qualifiedUSPerson : Bool := false
  meetsFilingRules : Bool := false
  deathThisYear : Option Date := none
  naturalized : Bool := false
  continuousResidence : Bool := false
  priorTaxImposed : Bool := false
  carryElected : Bool := false
  creditUsedCents : Nat := 0
  includedIfResident : Bool := false
  allowedBenefits : Nat := 0
  credit2014Cents : Nat := 0
  redemption303 : Bool := false
  finalOn : Option Date := none
  refundClaim : Option Date := none
  deriving Repr, ToJson, FromJson

namespace DomesticTrustAccount
def multiple (x : DomesticTrustAccount) :=
  x.trusts>1 && !(x.executorNamesOne && x.qualifiedUSPerson && x.meetsFilingRules)
def atEnd (x : DomesticTrustAccount) := x.event== .spouseDeath || x.event== .failsTrustTerms
def benefit (x : DomesticTrustAccount) := x.atEnd && x.includedIfResident
def amountInvolved (x : DomesticTrustAccount) :=
  if x.atEnd then x.amount-(if x.benefit then x.allowedBenefits else 0) else x.amount+x.paidByTrust
def determined (x : DomesticTrustAccount) :=
  x.finalOn.any (fun d=>d.valid && d.stamp<x.occurred.stamp)
def bill (x : DomesticTrustAccount) (countThis : Bool) :=
  let m := x.property.marital false
  let net := currentNetEstate x.estate - m
  transferBill {x.estate with
    allowableDeductions:=[],grossForTax:=net+x.priorTaxable+(if countThis then x.amountInvolved else 0)}
def history (x : DomesticTrustAccount) : Option QTax := do
  let entry ← x.property.qdot
  guard (x.occurred.valid && x.occurred.stamp≥x.estate.death.stamp &&
    Succession.secured entry.result && x.trusts>0 && x.property.marital false>0 &&
    x.deathThisYear.all (fun d=>d.valid && x.occurred.year==d.year && x.occurred.stamp≤d.stamp))
  let a ← x.bill true
  let b ← x.bill false
  return ⟨entry.result,x.multiple,x.naturalized,x.continuousResidence,!x.priorTaxImposed,x.carryElected,
    x.event,x.amountInvolved,x.determined,a.afterUnifiedCents,b.afterUnifiedCents⟩
def amountCents (x : DomesticTrustAccount) (finalTax : Bool) : Option Nat :=
  x.history.map fun q=> Succession.trustTaxCents {q with finalEstateTax:=q.finalEstateTax || finalTax} -
    (if x.benefit then x.credit2014Cents else 0)
def claimInTime (x : DomesticTrustAccount) :=
  x.finalOn.any fun d=>d.valid && x.refundClaim.any (fun c=>c.valid &&
    d.stamp≤c.stamp && c.stamp≤(ISO.afterMonths d 12).stamp)
def refundCents (x : DomesticTrustAccount) : Option Nat := do
  let paid ← x.amountCents false
  let actual ← x.amountCents true
  return if x.claimInTime then paid-actual else 0
def due (x : DomesticTrustAccount) : Date :=
  if x.atEnd then ISO.afterMonths x.occurred 9 else
  match x.deathThisYear with
  | some d => ISO.afterMonths d 9
  | none => ⟨x.occurred.year+1,4,15⟩
def lines (x : DomesticTrustAccount) : List EstimateLine :=
  let p := x.property.qdot
  let trust := p.map TrustTransferDate.result
  let t := metTest
  let h := x.history
  let check := fun (ok : Bool)=> t (h.isSome && ok)
  let charged := h.any Succession.taxableQ
  let distribution := charged && !x.atEnd
  let endTax := charged && x.atEnd
  let billRow := fun (m : Option Nat)=> installmentLine m.isSome (m.getD 0) ++
    missingEstimate m.isNone "Confirm the deduction, executor election, dates, prior events and estate calculation."
  let first := x.amountCents false
  let last := x.amountCents true
  let excess := first.getD 0 > last.getD 0
  let carry := x.naturalized && x.carryElected
  [t (trust.any Succession.secured),t trust.isSome,t (trust.any (·.eligibleUSTrusteeRequiredOrRegulatoryException)),
   t (trust.any (·.usTrusteeWithholdingRight)),t (trust.any (·.collectionRequirements)),
   t (trust.any (·.timelyIrrevocablyElected)),billRow first,t distribution,baseLine endTax x.amount,
   billRow last,billRow (h.map (·.taxIncludingEventCents)),baseLine charged x.amountInvolved,
   baseLine charged x.priorTaxable,billRow (h.map (·.taxOnlyPriorEventsCents)),
   rateAtRow (charged && !x.determined) 40 100,t excess,billRow first,billRow last,
   billRow x.refundCents ++ taxLine (excess && x.claimInTime) "Add statutory interest.",
   rateAtRow (charged && x.multiple) 40 100,t x.qualifiedUSPerson,t x.meetsFilingRules,
   check (x.event== .incomeToSpouse),check (x.event== .hardship && !x.multiple),
   check (x.event== .failsTrustTerms),quarterDate distribution x.due,quarterDate endTax x.due,
   taxLine charged "Each trustee personally liable subject to discharge.",numbers charged 2056,
   quarterDate charged x.occurred,t charged,baseLine (endTax && x.benefit) x.allowedBenefits,
   numbers (endTax && x.benefit && x.redemption303) 303,numbers charged 6161,baseLine distribution x.paidByTrust,
   check x.naturalized,t x.continuousResidence,t (!x.priorTaxImposed),t carry,baseLine carry x.priorTaxable,
   numbers carry 2001,numbers carry 2501,installmentLine carry x.creditUsedCents,t (h.any Succession.releasedSpouse),
   numbers distribution 1015,taxLine h.isSome "Withholding power alone preserves §2056(b)(5) or (7) qualification.",
   check (x.event== .reimbursementIncomeTax),t trust.isSome,baseLine true x.amount,numbers true 643,
   taxLine true "Include equivalent arrangements only to the extent prescribed.",
   t (trust.any (·.timelyIrrevocablyElected)),taxLine true "Apply implementing regulations to annuities and substitutes."]
end DomesticTrustAccount

def survivorCash (e : QEvent) : DomesticTrustAccount :=
  { estate:=domesticTransfer 2025 14490000,property:=transferInTime true,event:=e,
    occurred:=⟨2026,3,10⟩,amount:=200000,finalOn:=some ⟨2026,3,9⟩ }

set_option maxRecDepth 6000 in
theorem hardship_requires_coordination :
    (survivorCash .principal).amountCents false=some 8000000 ∧
    (survivorCash .hardship).amountCents false=some 0 ∧
    ({survivorCash .hardship with trusts:=2} : DomesticTrustAccount).amountCents false=some 8000000 ∧
    ({survivorCash .principal with naturalized:=true} : DomesticTrustAccount).amountCents false=some 0 :=
  by decide +kernel

def determinationRefund (d : Nat) : DomesticTrustAccount :=
  { survivorCash .principal with
    estate:=domesticTransfer 2025 14290000,
    finalOn:=some ⟨2026,12,10⟩,refundClaim:=some ⟨2027,12,d⟩ }

set_option maxRecDepth 6000 in
theorem highest_rate_refund_cutoff :
    (determinationRefund 10).refundCents=some 8000000 ∧
    (determinationRefund 11).refundCents=some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
