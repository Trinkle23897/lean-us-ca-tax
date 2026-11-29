import TaxLaw.AcceptableTaxReturn
namespace TaxLaw.GoodsLaw
open Lean
deriving instance Repr,ToJson,FromJson for PurchaseTax.Response
deriving instance Repr,ToJson,FromJson for Returns.Timing
structure Compliance where
    under : PurchaseTax.FiledUnder
    filedYear : Nat
    response : PurchaseTax.Response
    elapsedWorkingDays : Nat
    qualifiedUseReported : Bool
    amountsAndDays : Returns.Timing
    deriving Repr,ToJson,FromJson
structure Required where
    formMustAllowPayment : Bool
    responseSatisfiesDuty : Option Bool
    personalEntry : Option Returns.UseLine
    distribution : Option Returns.Applied
    transferTaxAndDataBy : Option Nat
    useTableBy : Option California.Date
    deriving Repr,ToJson,DecidableEq
def orderFor (x : Compliance) : Required :=
   let c := PurchaseTax.instructions x.under x.filedYear
   let a := x.amountsAndDays
   let covered := c.1 && x.qualifiedUseReported
   ⟨c.1, if c.1 then some (PurchaseTax.reviewForms x.response x.elapsedWorkingDays) else none,
    if c.2.2 then some (Returns.line91 a.useReported a.paidCDTFADirect) else none,
    if covered && x.filedYear ≥ 2015 then some (Returns.applyFirst a.payments a.useReported a.incomeDue) else none,
    if covered then some (PurchaseTax.transferDueBy a.taxReceivedOrdinal a.returnProcessedOrdinal) else none,
    if c.2.1 then PurchaseTax.tableCutoff x.filedYear else none⟩
def FTBRequirements (x : Compliance) (r : Required) :=
   let a := x.amountsAndDays
   (r.formMustAllowPayment ↔ x.under ≠ .other ∧ 2010 ≤ x.filedYear) ∧
   (r.responseSatisfiesDuty = if r.formMustAllowPayment then
     some (decide (x.elapsedWorkingDays ≤ 10 ∧
              (x.response = .approvedAndNotified ∨ x.response = .requestedEditsBeforeApproval))) else none) ∧
   (r.personalEntry = if x.under = .personal18501 ∧ x.filedYear ≥ 2017 then
                 some (Returns.line91 a.useReported a.paidCDTFADirect) else none) ∧
   (r.distribution = if x.qualifiedUseReported ∧ x.under ≠ .other ∧ 2015 ≤ x.filedYear then
              some (Returns.applyFirst a.payments a.useReported a.incomeDue) else none) ∧
   (r.transferTaxAndDataBy = if r.formMustAllowPayment ∧ x.qualifiedUseReported then
      some (max a.returnProcessedOrdinal a.taxReceivedOrdinal + 60) else none) ∧
   (r.useTableBy = if x.under ≠ .other ∧ x.filedYear ≥ 2011 then some ⟨x.filedYear,7,30⟩ else none)
theorem remittance_and_forms (x : Compliance) (v : Required) :
    some (orderFor x) = some v ↔ FTBRequirements x v := by
  obtain ⟨a,b,c⟩ := PurchaseTax.form_changes x.under x.filedYear
  have e := PurchaseTax.by_ten x.response x.elapsedWorkingDays
  have u := PurchaseTax.by_july x.filedYear
  cases v
  simp only [orderFor,FTBRequirements,Option.some.injEq,Required.mk.injEq,PurchaseTax.transferDueBy]
  grind (splits := 27)
theorem use_before_income (p u i : Nat) (w : Returns.Applied) :
    Returns.applyFirst p u i = w ↔
    w.toUse+w.useDue=u ∧ w.toIncome+w.incomeDue=i ∧
    w.toUse+w.toIncome+w.refund=p ∧ (w.useDue > 0 → w.toIncome+w.refund=0) ∧
       (w.incomeDue > 0 → w.refund=0) := by
   cases w; simp only [Returns.applyFirst,Returns.Applied.mk.injEq];omega
end TaxLaw.GoodsLaw
