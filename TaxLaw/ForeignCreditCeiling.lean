import TaxLaw.CreditFromProduction

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Capacity CreditYear)

-- Capital gain net income and net capital gain differ. Retain both
-- measures; the latter supplies only the preferential-rate adjustment.
structure CeilingBasis where
  foreignExcludingCapital : Int
  worldwideExcludingCapital : Int
  foreignGainNetIncome : Nat := 0
  gainNetIncome : Nat := 0
  foreignNetCapitalGain : Nat := 0
  domesticNetCapitalGain : Nat := 0
  netCapitalGain : Nat := 0
  foreignCapitalLossUsedAgainstDomestic : Nat := 0
  alternativeRateBP : Option Nat := none
  highestRateBP : Nat := 3700
  personalExemptionInWorldwide : Nat := 0
  personalExemptionInForeign : Nat := 0
  foreignPortionSpecifiedDividend : Nat := 0
  deductionsAllocatedToIncomeExcept951or951A : Nat := 0
  deductionsAllocatedToQualifyingStock : Nat := 0
  otherStockDeductionsIncludedDomestically : Nat := 0
  deriving Repr, ToJson, FromJson
def ratePortion (x : CeilingBasis) (n : Nat) :=
  if let some alt := x.alternativeRateBP then Markets.scaled n (x.highestRateBP-alt) x.highestRateBP else 0
def adjustedCapital (x : CeilingBasis) : Int × Int :=
  let f := min x.foreignGainNetIncome x.gainNetIncome
  let d := ratePortion x (min x.foreignNetCapitalGain x.netCapitalGain)
  let l := x.foreignCapitalLossUsedAgainstDomestic-ratePortion x (x.domesticNetCapitalGain-x.netCapitalGain)
  ((f:Int)-d-l, (x.gainNetIncome:Int)-ratePortion x x.netCapitalGain)
def adjustedCeilingBase (x : CeilingBasis) : Int × Int :=
  let c := adjustedCapital x
  let debit := (x.deductionsAllocatedToIncomeExcept951or951A:Int) +
    x.deductionsAllocatedToQualifyingStock - x.foreignPortionSpecifiedDividend
  (x.foreignExcludingCapital+c.1+x.personalExemptionInForeign+debit,
   x.worldwideExcludingCapital+c.2+x.personalExemptionInWorldwide+debit+x.otherStockDeductionsIncludedDomestically)
def capitalInputsValid (x : CeilingBasis) :=
  x.highestRateBP > 0 && x.highestRateBP ≤ 10000 &&
    x.alternativeRateBP.all (· ≤ x.highestRateBP) &&
    x.personalExemptionInForeign ≤ x.personalExemptionInWorldwide &&
    x.foreignNetCapitalGain ≤ x.foreignGainNetIncome && x.netCapitalGain ≤ x.gainNetIncome

structure SmallForeignCredit where
  individual : Bool
  joint : Bool
  solelyPassiveIgnoringHighTaxAndExportException : Bool
  qualifyingStatementsForAllItems : Bool
  taxesOnStatements : Nat
  elected : Bool
  deriving Repr, ToJson, FromJson
def election904j (x : SmallForeignCredit) :=
  x.elected && x.individual && x.solelyPassiveIgnoringHighTaxAndExportException &&
    x.qualifyingStatementsForAllItems && x.taxesOnStatements ≤ (if x.joint then 600 else 300)
def ceilingWithElection (x : Capacity) (small : Option SmallForeignCredit) : Option CreditYear := do
  guard (International.validFor x.ledger x.category)
  if let some j := small then
    if j.elected then
      guard (election904j j && j.taxesOnStatements == x.otherwiseAvailableNow)
      let now := min x.preCreditTax j.taxesOnStatements
      return ⟨x.preCreditTax,now,0,0,x.ledger.old.headD 0 + (j.taxesOnStatements-now),x.ledger.old.tail++[0]⟩
  return International.agedFTC x
def after2025 (description : String) : Finding :=
  [CodeConstructionLaw.clause True True (.instruction description)]

def limitationBackground (x : CeilingBasis) (r : Option CreditYear) : List Finding :=
  let ok := r.isSome
  let d := amountIf ok
  let c := adjustedCapital x
  let rate := x.alternativeRateBP.getD x.highestRateBP
  let pref := ok && x.alternativeRateBP.isSome
  let f := min x.foreignGainNetIncome x.gainNetIncome
  let net := min x.foreignNetCapitalGain x.netCapitalGain
  let adj := x.deductionsAllocatedToIncomeExcept951or951A+x.deductionsAllocatedToQualifyingStock
  let tell := instructionIf ok
  [d ((r.map (fun y => y.usedCurrent+y.usedCarried)).getD 0) ++
     d ((r.map (·.simpleLimit)).getD 0) ++ reviewIf (!ok) "Reconcile income, loss ordering, rate adjustment, carry balances and category.",
   d x.personalExemptionInWorldwide,tell "Limit capital gains and apply any rate differential.",
   amountIf (ok && !pref) f,instructionIf pref "Capital rate differential applies.",
   balanceIf pref (f-ratePortion x net),balanceIf pref c.2,
   amountIf pref (x.foreignCapitalLossUsedAgainstDomestic-ratePortion x (x.domesticNetCapitalGain-x.netCapitalGain)),
   tell "Apply prescribed qualified dividend adjustments.",
   tell "Use both netting measures.",d f,d x.foreignGainNetIncome,d x.gainNetIncome,
   d net,d x.foreignNetCapitalGain,d x.netCapitalGain,
   tell "Include amounts classified as gain from capital assets.",instructionIf pref "§1(h) applies.",
   amountIf pref (ratePortion x net),ratioIf pref (x.highestRateBP-rate) x.highestRateBP,
   ratioIf pref x.highestRateBP 10000,ratioIf pref rate 10000,ratioIf pref x.highestRateBP 10000,
   balanceIf ok (adjustedCeilingBase x).1 ++ balanceIf ok (adjustedCeilingBase x).2,
   d x.foreignPortionSpecifiedDividend,d (adj+x.otherStockDeductionsIncludedDomestically),
   d x.deductionsAllocatedToIncomeExcept951or951A,d x.deductionsAllocatedToQualifyingStock,
   tell "Apply §245A definitions.",
   after2025 "New tested-income deduction allocation.",after2025 "Allocate §250 and designated gross-up deductions.",
   after2025 "Do not apportion interest and research.",after2025 "Allow only other directly allocable deductions.",
   after2025 "Treat residual excluded expense as U.S. source.",
   after2025 "New inventory sourcing for the credit.",after2025 "Inventory sold abroad.",
   after2025 "Produced in the United States.",after2025 "Intended for foreign use.",
   after2025 "Production sourcing under §863(b).",after2025 "Attributable to foreign office.",
   after2025 "Cap at half of taxable income.",
   d ((r.map (·.carryBack)).getD 0) ++ d ((r.map (fun y => y.oldestToLatestNext.sum)).getD 0) ++
     d ((r.map (·.expires)).getD 0)]

def simplerCreditRows (j : Option SmallForeignCredit) (r : Option CreditYear) : List Finding :=
  let elect := r.isSome && j.any election904j
  let filing := j.any (·.individual)
  let tax := (j.map (·.taxesOnStatements)).getD 0
  let tell := instructionIf filing
  [instructionIf true "Apply anti-avoidance authority over domestic affiliates.",
   instructionIf true "Disregard §1504(b) exceptions.",instructionIf true "Use §1563(e) constructive ownership.",
   instructionIf true "Apply resourcing or consolidated return regulations where required.",
   amountIf elect ((r.map (·.usedCurrent)).getD 0),instructionIf elect "No ratio limitation.",
   amountIf elect 0,amountIf elect 0,instructionIf elect "Small individual credit election.",
   instructionIf (j.any (·.solelyPassiveIgnoringHighTaxAndExportException)) "Only qualifying foreign passive receipts.",
   amountIf filing (if j.any (·.joint) then 600 else 300),
   instructionIf (j.any (·.elected)) "Election claimed.",tell "Use qualified income and taxes.",
   tell "Review each item of passive income.",tell "Disregard §904(d)(2)(B)(iii).",
   instructionIf (j.any (·.qualifyingStatementsForAllItems)) "Each item on a qualifying statement.",
   amountIf filing tax,tell "Use §6724(d)(2) payee statements.",
   instructionIf true "Estates and trusts cannot elect.",instructionIf true "Check separate §960(c) increase on prior inclusions."]
end TaxLaw.CorporateEarningsLaw
