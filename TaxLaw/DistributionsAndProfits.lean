import TaxLaw.DistributingCorporation

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def inventoryAndCostEntries (t : ProfitsReturn) : List Finding :=
  let y := t.year
  let ok := returnValid t
  let item := amountIf ok
  let carrying := carryingCharges y
  let well := y.mines.filter (fun d => !d.mining616or617 && !d.unproductiveWell)
  let mine := y.mines.filter (·.mining616or617)
  let additional := fun ds : List DrillingOrMine => (ds.map (currentExpense (firstMonth y) (afterLast y))).sum
  let released := fun ds : List DrillingOrMine => (ds.map (mineExpense (firstMonth y) (afterLast y))).sum
  let l := y.lifo
  let special := ok && minorUSSource y
  [balanceIf ok (earningsBeforePayout y false),
   item carrying,amountIf (ok && carrying > 0) 0,item carrying,
   instructionIf ok "Capitalize otherwise deductible costs attributable to the construction period.",
   item y.constructionInterest,item y.constructionTax,item y.constructionOther,item carrying,
   instructionIf ok "Use the §263A(f) production period.",
   item (additional well),item (additional well),item (released well),
   item (additional mine),item (additional mine),item (released mine),
   item (released (mine.filter (fun d => d.productionFrom.any (· > d.incurred)))),
   item (released (mine.filter (fun d => d.productionFrom.any (· ≤ d.incurred)))),
   instructionIf ok "Disregard the deduction elections in §§173 and 248 for E&P.",
   balanceIf ok (reserveMovement l),item (reserve l),item (fifoInventory l),item l.lifo472,
   instructionIf ok "Use the statutory inventory definitions.",
   item l.lifo472,instructionIf ok "Include stock in trade and other closing inventory property.",
   item (fifoInventory l), amountIf (ok && l.retailValue.isSome) (fifoInventory l),
   amountIf (ok && l.retailValue.isNone) (min l.cost l.market),
   balanceIf ok y.installmentProfitFull,balanceIf ok y.contractProfitPercentageMethod,
   amountIf (ok && t.redemptionCap302aOr303.isSome) (earnings312 t false).reduction,
   instructionIf special "Foreign corporation with U.S. source gross below one fifth.",
   instructionIf special "The LIFO and contract provisions cover years beginning after 1985.",
   instructionIf special "The installment provision covers years beginning after 1987.",
   instructionIf ok "Determine issue price and OID under part V of subchapter P."]

-- §24457 removes the one-year federal REIT exception. It does
-- not itself create a state deduction under §179D.
structure RecoveryPair where
  federal : ExpensedAsset
  state : ExpensedAsset
  reit : Bool
  stateAllowanceIndependentlyDetermined : Bool
  deriving Repr, FromJson, ToJson
def greenBuilding : RecoveryPair := ⟨⟨20000,0,true,true⟩,⟨0,0,true,true⟩,true,true⟩
def recoveryPairRows (p : RecoveryPair) : List Finding :=
  [[clause (p.reit ∧ p.federal.section179D) False (.dollars (expensedYear false p.reit p.federal)),
    clause p.stateAllowanceIndependentlyDetermined False (.dollars (expensedYear true p.reit p.state)),
    clause (¬p.stateAllowanceIndependentlyDetermined) False (.review "Verify California eligibility and amount separately.")]]

inductive DistributingCompany where
  | asset311 (item : PropertyPayout)
  | profits312 (item : ProfitsReturn)
  | character316 (item : DividendLedger)
  | green24457 (item : RecoveryPair)
  deriving Repr, FromJson, ToJson
def companyProfitPlan : DistributingCompany → Plan Effect
  | .asset311 p => ⟨"US:311",propertyRows p⟩
  | .profits312 x => ⟨"US:312",distributionEntries x ++ depreciationAndDebtEntries x ++ inventoryAndCostEntries x⟩
  | .character316 d => ⟨"US:316",dividendRows d⟩
  | .green24457 p => ⟨"24457",recoveryPairRows p⟩
abbrev profitsAndPayoutRule := readPlan companyProfitPlan
theorem profitsAndPayout_cases (k : String) (q : DistributingCompany) (v : Judgments Effect) :
    resolve (profitsAndPayoutRule k) q = some v ↔ permits (profitsAndPayoutRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
