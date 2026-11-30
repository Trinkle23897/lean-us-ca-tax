import TaxLaw.MarketEntries
import TaxLaw.HeldDeposit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure TaxReserveFacts where
  eligibleUnassessed : Bool
  deposited : List Remedy.Tranche
  usedForTax : Nat
  usedByDesignation : Option (List Nat) := none
  requestedInWriting : Nat
  jeopardy : Bool := false
  interestUntil : California.Date
  bothReasonableGrounds : Bool := false
  specifiedDisputeEstimate : Nat := 0
  firstLetterAmount : Option Nat := none
  deriving Repr, ToJson, FromJson
def disputeMaximum (x : TaxReserveFacts) :=
  max (if x.bothReasonableGrounds then x.specifiedDisputeEstimate else 0) (x.firstLetterAmount.getD 0)
abbrev DepositBalances := Remedy.Unused
def cashDeposits (x : TaxReserveFacts) : Option DepositBalances := do
  let q : Remedy.Reserve :=
    ⟨x.eligibleUnassessed,x.deposited,x.usedForTax,x.requestedInWriting,x.jeopardy,x.interestUntil⟩
  guard (Remedy.originalAmount (x.deposited.filter (·.attributableDisputable)) ≤ disputeMaximum x)
  match x.usedByDesignation with
  | none => (Remedy.payReserve q).toOption
  | some used =>
    guard (used.length == x.deposited.length && used.sum == x.usedForTax)
    let paired := used.zip x.deposited
    guard (paired.all (fun (n,t) => n ≤ t.principal))
    let remaining := paired.map (fun (n,t) => {t with principal := t.principal-n})
    let out ← (Remedy.payReserve {q with deposited := remaining, usedForTax := 0}).toOption
    let corrected := (used.zip out.inOriginalOrder).map (fun (n,t) => {t with treatedAsPaidWhenDeposited := n})
    return {out with inOriginalOrder := corrected}
def reservedTax : TaxReserveFacts :=
  let q := Remedy.kept false
  {eligibleUnassessed := true, deposited := q.deposited, usedForTax := q.usedForTax,
   requestedInWriting := q.requestedInWriting, interestUntil := q.interestUntil, firstLetterAmount := some 16000}
theorem allocation_changes_unused_deposit :
    (cashDeposits reservedTax).map (fun v => v.inOriginalOrder.map (·.withdrawnAmount)) = some [0,1000,6000] ∧
    (cashDeposits {reservedTax with usedByDesignation := some [0,3000,6000]}).map
      (fun v => v.inOriginalOrder.map (·.withdrawnAmount)) = some [7000,0,0] := by decide +kernel

def cashTaxReserveRows (x : TaxReserveFacts) : TradeRows :=
  let v := cashDeposits x
  let ok := v.isSome

  List.flatten
    [[[valueIf ok (Remedy.originalAmount x.deposited)],
      [valueIf ok x.usedForTax],
      [valueIf ok ((v.map (·.requestedReturnRequiredHere)).getD 0 : Nat)],
      [ratioIf ok ((v.map (·.interestRoundedByTrancheCents)).getD 0 : Nat) 100],
      [valueIf ok (disputeMaximum x)],
      [valueIf x.firstLetterAmount.isSome (x.firstLetterAmount.getD 0 : Nat)]],
     List.replicate 4 [traceIf x.bothReasonableGrounds "Disputable item"],
     [[valueIf x.firstLetterAmount.isSome (x.firstLetterAmount.getD 0 : Nat)],
      [ratioIf ok ((v.map (·.interestRoundedByTrancheCents)).getD 0 : Nat) 100],
      [traceIf (ok && x.usedByDesignation.isNone) "Earliest deposits used first"],
      [traceIf ok "Latest remaining deposits returned first"]]]

def depositInterestCalcRule (k : String) (x : TaxReserveFacts) : Option (Resolution DepositBalances) := do
  guard (["US:6603"].contains k)
  let r ← cashDeposits x
  return .onlyWhen true r r

theorem depositInterestCalc_exact (k : String) (x : TaxReserveFacts) (r : DepositBalances) :
    resolve (depositInterestCalcRule k) x = some r ↔ permits (depositInterestCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DepositInterestQuestion where
  | cashTaxReserve (facts : TaxReserveFacts)
  deriving Repr, ToJson, FromJson

def depositInterestPlan : DepositInterestQuestion → Plan TradeEffect
  | .cashTaxReserve x => ⟨"US:6603",cashTaxReserveRows x⟩

abbrev depositInterestRule := readPlan depositInterestPlan
theorem depositInterest_cases (k : String) (x : DepositInterestQuestion) (v : Judgments TradeEffect) :
    resolve (depositInterestRule k) x = some v ↔ permits (depositInterestRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
