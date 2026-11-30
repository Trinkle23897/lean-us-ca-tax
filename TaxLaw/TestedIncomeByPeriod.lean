import TaxLaw.LastDayInternationalOwner

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Overseas (Tested GrossUp)
inductive TestedIncomeSource where
  | included | taxedUS952b | subpartItem | highTaxException | relatedDividend | oilGasExtraction
  deriving Repr, DecidableEq, ToJson, FromJson
structure TestedReceipt where
  origin : TestedIncomeSource
  gross : Nat
  expensesOtherThanForeignTax : Nat
  deductibleForeignTax : Nat
  creditableForeignTax : Nat
  deriving Repr, ToJson, FromJson
-- Treas. Reg. §1.951A-3(f), allowing at most one partial quarter.
-- Qualifying ADS bases include the relevant partnership and dual-use
-- adjustments; foreign currency conversion takes place before input.
structure TangibleQuarters where
  fullClosings : List Nat
  partialClosingBasis : Nat := 0
  partialDays : Nat := 0
  deriving Repr, ToJson, FromJson
def adjustedTangible (x : TangibleQuarters) :=
  (365*x.fullClosings.sum + 4*x.partialClosingBasis*x.partialDays + 730) / 1460
def quartersValid (x : TangibleQuarters) :=
  x.fullClosings.length ≤ 4 && (x.partialDays > 0 || !x.fullClosings.isEmpty) &&
    (x.partialDays > 0 || x.partialClosingBasis == 0) &&
    (x.partialDays == 0 || (x.partialDays < 92 && x.fullClosings.length < 4))
structure TestedAllocation where
  focalItems : List TestedReceipt
  quarters : TangibleQuarters
  interestExpenseNetOfSpecialAdjustments : Nat
  interestTakenInIncome : Nat
  otherCFCsAfterProRata : List Tested
  ownedAllFocalCFCThroughIts2025Period : Bool
  eligibleClassificationsAndSection951aProrationsVerified : Bool
  deriving Repr, ToJson, FromJson
def totalTestedGross (x : TestedAllocation) (kind : TestedIncomeSource) :=
  ((x.focalItems.filter (·.origin == kind)).map (·.gross)).sum
def testedCosts (x : TestedAllocation) :=
  ((x.focalItems.filter (·.origin == .included)).map (fun p => p.expensesOtherThanForeignTax+p.deductibleForeignTax)).sum
def focalTested (x : TestedAllocation) : Tested :=
  let profit := (totalTestedGross x .included:Int)-testedCosts x
  let tax := ((x.focalItems.filter (·.origin == .included)).map (·.creditableForeignTax)).sum
  ⟨profit,adjustedTangible x.quarters,x.interestExpenseNetOfSpecialAdjustments,x.interestTakenInIncome,tax⟩
def allTested (x : TestedAllocation) := focalTested x :: x.otherCFCsAfterProRata
def netInclusion951A (x : TestedAllocation) : Option GrossUp := do
  guard (x.ownedAllFocalCFCThroughIts2025Period && x.eligibleClassificationsAndSection951aProrationsVerified &&
     quartersValid x.quarters)
  return Overseas.deemed true (Overseas.aggregate (allTested x))
def allocatedGILTI (x : TestedAllocation) : Nat :=
  let income := Overseas.aggregate (allTested x)
  DRD.ratio (focalTested x).net.toNat income.positive (Overseas.low2025 income)
def contribution951ARows (x : TestedAllocation) : List Finding :=
  let result := netInclusion951A x
  let ok := result.isSome
  let t := Overseas.aggregate (allTested x)
  let focal := (focalTested x).net
  let n := amountIf ok
  let byKind := fun kind => n (totalTestedGross x kind)
  [optionalAmount (result.map (·.inclusion)) ++ reviewIf (!ok) "Check tested items, ADS bases, years, taxes and shareholder allocation.",
   n t.tangible ++ n t.specifiedInterest ++ n (Overseas.exemptYield t) ++
     instructionIf ok "Pre-2026 GILTI subtracts the net deemed tangible income return.",
   n (Overseas.netIncome t),n t.positive,n t.loss,
   balanceIf ok focal,n focal.toNat,
   byKind .included,byKind .taxedUS952b,byKind .subpartItem,byKind .highTaxException,
   byKind .relatedDividend,byKind .oilGasExtraction,n (testedCosts x),n (-focal).toNat,
   n (-focal).toNat ++ instructionIf (ok && focal < 0) "Increase CFC earnings and profits for §952(c)(1)(A).",
   countIf ok (allTested x).length,
   instructionIf ok "Apply the pre-2026 §951(a)(2) allocation including the shared dividend reduction.",
   instructionIf ok "Actual §958(a) holding on the last CFC day.",
   instructionIf ok "Company controlled during the year.",
   n (allocatedGILTI x) ++ instructionIf ok "Coordinate §§959, 961, 962, 1248 and the other enumerated provisions.",
   instructionIf ok "Use prescribed company-level coordination for other provisions.",
   n (allocatedGILTI x),amountIf (ok && focal ≤ 0) 0,
   shareIf (ok && focal > 0) ((Overseas.low2025 t)*focal.toNat) t.positive,
   n focal.toNat,n t.positive]
def twoTestedFirms : TestedAllocation :=
  ⟨[⟨.included,145000,31000,14000,14000⟩,⟨.relatedDividend,28000,0,0,0⟩],
    ⟨[250000,300000,310000,340000],0,0⟩,13000,3000,[⟨-20000,50000,0,0,0⟩],true,true⟩
def decemberTangible : TestedAllocation :=
  ⟨[⟨.included,16000,4500,1500,1500⟩],⟨[],365000,31⟩,0,0,[],true,true⟩
theorem december_tangible_is_prorated :
    netInclusion951A twoTestedFirms = some ⟨60000,8400,6720⟩ ∧
    netInclusion951A decemberTangible = some ⟨6900,1035,828⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
