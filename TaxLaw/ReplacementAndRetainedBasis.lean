import TaxLaw.ForeignCorporateExchange

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (clause)

structure Liability358 where
  assumed : Nat
  asConsideration : Bool
  excluded357c3 : Bool
  businessTransferred : Bool
  almostAllAssociatedAssetsTransferred : Bool
  secretaryDisallowsBusinessException : Bool := false
  deriving Repr, FromJson, ToJson
def moneyDebt (l : Liability358) := l.asConsideration && !l.excluded357c3
def avoided358h (l : Liability358) := l.businessTransferred && !l.secretaryDisallowsBusinessException
def excessReductionDebt (l : Liability358) := !moneyDebt l && !avoided358h l

-- One surrendered lot (or a §351/361 allocation pool under Reg.
-- §1.358-2(b)). The amounts exclude other surrendered lots. For
-- §355 retained shares count on both sides. Amounts under §358(g)
-- are those attributable to this lot. Split pools when allocation
-- across the classes would differ from relative fair values.
structure ReplacementLot where
  event : Transaction367
  oldBasisIncludingDeemedSurrender : Nat
  cash : Nat
  otherPropertyValues : List Nat
  receivedNonrecognitionValues : List Nat
  retainedDistributingValues : List Nat := []
  selectedClass : Nat
  dividend : Nat
  otherRecognizedGain : Nat
  recognizedLoss : Nat
  debts : List Liability358
  acquiringCorporationIssuesOwnOrParentEquity : Bool := false
  equityOrSecuritiesOfAnotherParty361 : Bool := true
  inside1504aIgnoringB : Bool := false
  stockInMember : Bool := false
  heldByDifferentMember : Bool := false
  regulatoryAffiliatedBasisChange : Int := 0
  valuesCharacterAndAllocationScope2025Confirmed : Bool
  deriving Repr, FromJson, ToJson
def listed358 (t : Transaction367) := (listed367a t && t != .liquidation332) || spinDistribution t
def exchange361 (t : Transaction367) := t == .exchange361ab || t == .other361
def receiptValues (x : ReplacementLot) :=
  x.receivedNonrecognitionValues ++ if spinDistribution x.event then x.retainedDistributingValues else []
def debtTotals (x : ReplacementLot) (test : Liability358 → Bool) :=
  ((x.debts.filter test).map (·.assumed)).sum
def basisSubtract (x : ReplacementLot) :=
  x.otherPropertyValues.sum+x.cash+debtTotals x moneyDebt+x.recognizedLoss
def basisAdd (x : ReplacementLot) := x.dividend+x.otherRecognizedGain
def affiliatedChangeAllowed (x : ReplacementLot) :=
  spinDistribution x.event && x.inside1504aIgnoringB && x.stockInMember && x.heldByDifferentMember
def uncutBasis (x : ReplacementLot) :=
  let sub := Reorg.replacementCost x.oldBasisIncludingDeemedSurrender (x.otherPropertyValues.sum+x.cash)
    (debtTotals x moneyDebt) (basisAdd x) x.recognizedLoss 0 (receiptValues x).sum true
  (sub : Int) + if affiliatedChangeAllowed x then x.regulatoryAffiliatedBasisChange else 0
def basisAfterDebt (x : ReplacementLot) :=
  Reorg.replacementCost (uncutBasis x).toNat 0 0 0 0 (debtTotals x excessReductionDebt) (receiptValues x).sum false
def validReplacement (x : ReplacementLot) :=
  x.valuesCharacterAndAllocationScope2025Confirmed && x.selectedClass < (receiptValues x).length &&
    (receiptValues x).sum > 0 && x.oldBasisIncludingDeemedSurrender+basisAdd x ≥ basisSubtract x &&
    uncutBasis x ≥ 0 && (affiliatedChangeAllowed x || x.regulatoryAffiliatedBasisChange == 0) &&
    (spinDistribution x.event || x.retainedDistributingValues.isEmpty) &&
    (!exchange361 x.event || x.equityOrSecuritiesOfAnotherParty361)
def selectedBasis358 (x : ReplacementLot) :=
  let values := receiptValues x
  (basisAfterDebt x * (values[x.selectedClass]?).getD 0,values.sum)
theorem debt_hits_only_excess (x : ReplacementLot) :
    let before := (uncutBasis x).toNat
    let after := basisAfterDebt x
    min before (receiptValues x).sum ≤ after ∧ after ≤ before ∧
      before-after ≤ debtTotals x excessReductionDebt := by
  simp only [basisAfterDebt,Reorg.replacementCost,Bool.false_eq_true,↓reduceIte]; omega
def retainedAndNew : ReplacementLot :=
  {event := .distribution356,oldBasisIncludingDeemedSurrender := 400,cash := 10,
   otherPropertyValues := [20],receivedNonrecognitionValues := [180],retainedDistributingValues := [120],
   selectedClass := 1,dividend := 0,otherRecognizedGain := 0,recognizedLoss := 0,
   debts := [⟨50,false,false,false,true,false⟩],valuesCharacterAndAllocationScope2025Confirmed := true}
theorem retained_cost_split :
    validReplacement retainedAndNew ∧ basisAfterDebt retainedAndNew = 320 ∧
    selectedBasis358 retainedAndNew = (38400,300) ∧
    basisAfterDebt {retainedAndNew with debts := [⟨50,false,false,true,true,false⟩]} = 370 ∧
    basisAfterDebt {retainedAndNew with debts := [⟨100,false,false,false,true,false⟩]} = 300 :=
  by decide +kernel

def replacementRows (x : ReplacementLot) : List Finding :=
  let scope := listed358 x.event && !x.acquiringCorporationIssuesOwnOrParentEquity
  let ok := scope && validReplacement x
  let sel := selectedBasis358 x
  let spin := ok && spinDistribution x.event
  let group := spin && x.inside1504aIgnoringB
  let debt := fun f => amountIf ok (debtTotals x f)
  let amt := amountIf ok
  let deduct := debtTotals x excessReductionDebt
  [[clause ok False (.dollars (basisAfterDebt x)),
    clause (scope ∧ ¬ok) False (.review "Check allocation pools, party shares, debt, gain and basis adjustments.")],
   amt x.oldBasisIncludingDeemedSurrender,amt (basisSubtract x),amt x.otherPropertyValues.sum,
   amt (x.cash+debtTotals x moneyDebt),amt x.recognizedLoss,amt (basisAdd x),amt x.dividend,amt x.otherRecognizedGain,
   amt x.otherPropertyValues.sum, shareIf ok sel.1 sel.2,
   amountIf spin x.retainedDistributingValues.sum,
   instructionIf spin "Treat retained shares or securities as surrendered and received again.",
   debt moneyDebt,debt (·.excluded357c3),
   instructionIf (listed358 x.event && x.acquiringCorporationIssuesOwnOrParentEquity) "Determine corporate basis under §362.",
   instructionIf (scope && exchange361 x.event) "Only stock or securities in another party qualify under §361.",
   instructionIf group "Apply the Secretary's affiliated-group basis adjustments.",
   instructionIf (group && x.stockInMember) "Stock in an affiliated member.",
   instructionIf (group && x.heldByDifferentMember) "Stock held by another affiliated member.",
   balanceIf (ok && affiliatedChangeAllowed x) x.regulatoryAffiliatedBasisChange,
   amt ((uncutBasis x).toNat-basisAfterDebt x),debt (fun _ => true),amt deduct,
   debt (fun l => !moneyDebt l && avoided358h l),debt (fun l => !moneyDebt l && avoided358h l),
   instructionIf (ok && x.debts.any (·.almostAllAssociatedAssetsTransferred))
     "Reg. §1.358-5 disables §358(h)(2)(B) for 2025 exchanges.",
   instructionIf ok "Count fixed and contingent obligations outstanding at exchange."]
end TaxLaw.CorporateEarningsLaw
