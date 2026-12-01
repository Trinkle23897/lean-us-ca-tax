import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumIndividual
import TaxLaw.CheckFederalOwnerSale

namespace TaxLaw.CheckFederalMinimumInvestor
open Lean StatutoryCheck

-- Linked figures for the direct-stock branch of §1. Other §57
-- preferences exclude this lot. A separately supplied AMT gain mix
-- includes the sale and any recomputed AMT basis or loss adjustments.
structure Facts where
  transaction : CheckFederalOwnerSale.Facts
  itemizedTaxes56Cents : Nat
  details : CheckFederalMinimumReturn.Details
  deriving Repr, ToJson, FromJson

def withStock (x : Facts) (r : CheckFederalOwnerSale.Tax) : CheckFederalMinimumReturn.Facts :=
  let personal := CheckFederalOwnerSale.reported x.transaction r.changeToIncomeDollars
  let gains := CheckFederalOwnerSale.combined x.transaction r.stock
  let pref := (r.stock.preference20000thsOfCent+1000000)/2000000
  let d := {x.details with otherPreferences57 := pref :: x.details.otherPreferences57}
  ⟨.household personal x.itemizedTaxes56Cents,CheckFederalCapitalCharacter.character gains,d⟩

noncomputable def alternative (x : Facts) (r : CheckFederalOwnerSale.Tax) : CheckFederalMinimumReturn.Facts :=
  let q := CheckFederalOwnerSale.reported x.transaction r.changeToIncomeDollars
  let m := CheckFederalCapitalCharacter.sectionH (CheckFederalOwnerSale.combined x.transaction r.stock)
  ⟨.household q x.itemizedTaxes56Cents,m,{x.details with
    otherPreferences57 := (r.stock.preference20000thsOfCent+1000000)/2000000 :: x.details.otherPreferences57}⟩

theorem gains_and_preferences (x : Facts) (r : CheckFederalOwnerSale.Tax) :
    withStock x r = alternative x r := by
  simp [withStock,alternative,CheckFederalCapitalCharacter.rate_characters]

structure Total where
  sale : CheckFederalOwnerSale.Tax
  minimum : CheckFederalMinimumIndividual.Assessment
  comparativeRegularPlusAMTAndNIIT : Nat
  deriving Repr, DecidableEq, ToJson

def combine (r : CheckFederalOwnerSale.Tax) (m : CheckFederalMinimumIndividual.Assessment) : Total :=
  let niit := (r.section1411.tax12000thsOfCent+600000)/1200000
  ⟨r,m,m.tax.comparativeRegular + m.tax.additional55 + niit⟩

def finish (r : CheckFederalOwnerSale.Tax) : Outcome CheckFederalMinimumIndividual.Assessment → Outcome Total
  | .ordinary a => .ordinary (combine r a)
  | .special a => .special (combine r a)
  | .needs why => .needs why
  | .outside => .outside

def link (x : Facts) : Outcome CheckFederalOwnerSale.Tax → Outcome Total
  | .ordinary r | .special r =>
    finish r (CheckFederalMinimumIndividual.run (withStock x r))
  | .needs why => .needs why
  | .outside => .outside

def ordinaryYear (x : Facts) :=
  x.details.foreign2555.isNone && x.details.months443d.getD 12 == 12

def run (x : Facts) : Outcome Total :=
  if ordinaryYear x then link x (CheckFederalOwnerSale.run x.transaction)
  else .needs CheckFederalOwnerSale.evidence

def jointResult (x : Facts) (r : Outcome CheckFederalOwnerSale.Tax) (y : Outcome Total) : Prop :=
  match r with
  | .outside => y = .outside
  | .needs reason => y = .needs reason
  | .ordinary t | .special t =>
    ∃ m, CheckFederalMinimumIndividual.law (alternative x t) m ∧ y = finish t m

def law (x : Facts) (y : Outcome Total) : Prop :=
  (¬ordinaryYear x ∧ y = .needs CheckFederalOwnerSale.evidence) ∨
    (ordinaryYear x ∧ ∃ r, CheckFederalOwnerSale.law x.transaction r ∧ jointResult x r y)

theorem agrees (x : Facts) (y : Outcome Total) : run x = y ↔ law x y := by
  have amount (r : Outcome CheckFederalOwnerSale.Tax) : link x r = y ↔ jointResult x r y := by
    cases r <;> simp [link,jointResult,gains_and_preferences,← CheckFederalMinimumIndividual.agrees,eq_comm]
  simp only [run,law,← CheckFederalOwnerSale.investor_due,← amount,exists_eq_left']
  grind

def tax (x : CheckFederalOwnerSale.Facts) : Option (Int × Nat × Nat × Nat) :=
  match run ⟨x,0,{}⟩ with
  | .ordinary a =>
    some (a.minimum.startingIncomeAfterAdjustments,a.minimum.tax.tentativeMinimum,
      a.minimum.tax.additional55,a.comparativeRegularPlusAMTAndNIIT)
  | _ => none

theorem direct_transaction_in_all_three_taxes :
    tax CheckFederalOwnerSale.investor = some (3395000,668633,25958,788295) ∧
    tax CheckFederalOwnerSale.reinvest = some (195000,15080,0,23396) := by decide +kernel


-- Change only the initial dates of the example. At 50% exclusion
-- $4.7m is excluded, 7% of that amount ($329k) is a §57(a)(7)
-- preference, and the other $4.7m is §1(h) 28-percent rate gain.
theorem partial_exclusion_raises_minimum :
  let sale := CheckFederalOwnerSale.investor
  let q := sale.stock.stock
  let date := {q.issued.corporation.date with year := 2008}
  let issuance := {q.issued with
    corporation := {q.issued.corporation with date},
    periods := q.issued.periods.map (fun p => {p with corporateFormation := date})}
  let older := {sale with stock := {sale.stock with stock := {q with issued := issuance}}}
  CheckFederalOwnerSale.amounts older = some (7900000,1960074,298262,2258336) ∧
    tax older = some (8424000,2087666,127592,2385928) := by decide +kernel

end TaxLaw.CheckFederalMinimumInvestor
