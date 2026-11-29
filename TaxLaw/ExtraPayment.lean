import TaxLaw.WageWithholding
import TaxLaw.GainsLedger
namespace TaxLaw.Withheld
open Lean

-- All other evaluated payments are supplied as already allowed on
-- these returns. Do not label payroll deposits as income-tax credits.
structure Bonus where
  recipientBeforeGrossW2 : Personal.Input
  extra : ExtraPay
  otherFederalIncomeTaxPaymentsCents : Nat
  otherCaliforniaIncomeTaxPaymentsCents : Nat
  onlyTaxablePayMatchingMedicareBothStatesAllOtherPaymentsFinal : Bool
  deriving Repr, ToJson, FromJson
structure BonusTax where
  grossEligibleForLower : Nat
  usHeldCents : Nat
  caHeldCents : Nat
  owner : Personal.Output
  usBalanceCents : Int
  caBalanceCents : Int
  balanceBeforePenaltyCents : Int
  deriving Repr, ToJson
def payrollBalance (p : Bonus) (m : Personal.Output) : BonusTax :=
  let x := p.extra
  let u := extraUS x
  let c := extraCA x
  let federal := 100*m.federal.line.netTax-p.otherFederalIncomeTaxPaymentsCents-u
  let state := 100*m.california.netTax-p.otherCaliforniaIncomeTaxPaymentsCents-c
  ⟨lowBand x,u,c,m,federal,state,federal+state⟩
theorem liability_unchanged (b : Bonus) (r : Personal.Output) :
    (payrollBalance b r).balanceBeforePenaltyCents + extraUS b.extra + extraCA b.extra +
        b.otherFederalIncomeTaxPaymentsCents + b.otherCaliforniaIncomeTaxPaymentsCents =
        100*(r.federal.line.netTax+r.california.netTax) := by
  simp only [payrollBalance]; omega
def addPayment (p : Bonus) : Except String BonusTax := do
  let taxpayer := p.recipientBeforeGrossW2
  let h := taxpayer.base.household
  if !p.onlyTaxablePayMatchingMedicareBothStatesAllOtherPaymentsFinal || !Markets.supported taxpayer ||
     !flat p.extra || taxpayer.wageBases.isSome || h.wages.toNat < p.extra.earlierSupplemental then
    throw "One primary employee, regular taxable gross supplemental pay subject to both flat methods, eligible separate identification, certified prior taxes paid and any 8959 credits. Exclude other withholding, option or preferential deductions."
  let report := {taxpayer with base := {taxpayer.base with household := {h with wages := h.wages+p.extra.now}}}
  return payrollBalance p (← Personal.calculate report)
def paidSalary (bonus : Bool) (earlier := 995000) : Bonus :=
  ⟨Markets.pay 1160000,⟨earlier,12000,true,true,bonus⟩,34000000,8500000,true⟩
def backupPay (q : Backup) : Except String HeldBoth := do
  if (q.interestOrDividend && q.ordinaryInstitutionLoanRelease) || q.alsoHereRequiredCents > q.amount*100 then
    throw "Inconsistent reportable item or state withholding."
  let u := if q.reportableUS && mustBackup q then 24*q.amount else 0
  let a := localBackup q
  return ⟨u,a,0,0,a+u⟩
def unidentified (interest : Bool) : Backup :=
  ⟨10000,true,true,interest,false,true,false,true,if interest then 0 else 70000⟩
end TaxLaw.Withheld
