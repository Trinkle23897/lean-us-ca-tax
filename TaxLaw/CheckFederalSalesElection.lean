import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalLevies
import TaxLaw.CheckFederalSalesWorksheet

namespace TaxLaw.CheckFederalSalesElection
open Lean StatutoryCheck

open OptionalSales
open TaxCode.Individual (Filing)
open CheckFederalLevies (Payor separate)

def amount (t : Bool) (r : Charge) := if t then supplement r else actual r

def rulePrice (r : Charge) : Nat :=
  match r.item with
  | .vehicle _ => min (general r) (net r)
  | .food | .medicalSupplies | .clothing => if r.paidPPM > r.generalPPM then 0 else net r
  | _ => if r.paidPPM ≠ r.generalPPM then 0 else net r

def charge164 (t : Bool) (r : Charge) : Nat :=
  if r.paid.valid2025 && r.stateLocalTaxPaidByConsumer && !r.business &&
      r.onBuyerOrSeparatelyStated && broad r.nature && (!t || specified r.item) then
    rulePrice r
  else 0

theorem price_exact (t : Bool) (r : Charge) : amount t r = charge164 t r := by
  have h : actual r = if eligible r then rulePrice r else 0 := by
    simp only [actual,rulePrice]
    cases z : r.item <;> simp [Nat.min_comm] <;> grind
  simp only [amount,supplement,charge164,h,eligible]
  grind

/-- Income is the 1040 whole-dollar amount. Family size includes
    the filer plus the count in covered. -/
structure TableDistricts where
  excluded : BeyondAGI
  dependents : Nat
  eligibleNonjointSpouse : Bool
  first : Place
  moved : List Move
  deriving Repr, ToJson, FromJson

inductive Method where
  | income
  | actualPay (personalReceipts : List Charge)
  | table (districts : TableDistricts) (specifiedReceipts : List Charge)
  deriving Repr, ToJson, FromJson

def replacing : Method → Bool
  | .income => false
  | _ => true

def tableParts (s : Filing) (agi : Int) (q : TableDistricts) : Option (List Part) := do
  guard (!q.eligibleNonjointSpouse || s == .mfs || s == .hoh)
  guard (q.excluded.rollovers ≤ q.excluded.otherRetirementExcludedIncludingRollovers)
  let size := covered ⟨s,agi,q.excluded,q.dependents,q.eligibleNonjointSpouse,none⟩
  let income := (totalIncome agi q.excluded).toNat
  CheckFederalSalesWorksheet.travel income size q.first q.moved

def enabled (m : Election) (p : Payor) (other : Option Election) (xs : List Charge) :=
  permitted m (separate p) other && xs.all reconciled && decide (xs.map Charge.id).Nodup

def salesCents (p : Payor) (agi : Int) (spouse : Option Election) (m : Method) : Option Nat := do
  match m with
  | .income => return 0
  | .actualPay xs =>
    guard (enabled .receipts p spouse xs)
    return (xs.map actual).sum
  | .table q xs =>
    let .person filing := p | none
    guard (enabled .table p spouse xs)
    let parts ← tableParts filing agi q
    return 100*finalDollars (totalSales (CheckFederalSalesWorksheet.worksheets parts) (line7 xs))

def ruleSales (p : Payor) (agi : Int) (spouse : Option Election) (m : Method) : Option Nat :=
  match m with
  | .income => some 0
  | .actualPay xs =>
    if enabled .receipts p spouse xs then some (xs.map (charge164 false)).sum else none
  | .table q xs =>
    match p with
    | .person filing =>
      if enabled .table p spouse xs then
        (tableParts filing agi q).map fun parts =>
          100*finalDollars (CheckFederalSalesWorksheet.totalDue parts (xs.map (charge164 true)).sum)
      else none
    | _ => none

theorem election_exact (p : Payor) (agi : Int) (spouse : Option Election) (m : Method) :
    salesCents p agi spouse m = ruleSales p agi spouse m := by
  have h : actual = charge164 false := funext (price_exact false)
  have k : supplement = charge164 true := funext (price_exact true)
  cases m with
  | income => rfl
  | actualPay xs => cases t : enabled .receipts p spouse xs <;> simp [salesCents,ruleSales,guard,h,t]
  | table q xs =>
    cases p with
    | person status =>
      cases t : enabled .table (.person status) spouse xs <;> cases a : tableParts status agi q <;>
        simp [salesCents,ruleSales,guard,line7,k,t,a,CheckFederalSalesWorksheet.every_worksheet]
    | _ => rfl

end TaxLaw.CheckFederalSalesElection
