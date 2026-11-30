import TaxLaw.IncomeAtCommercialDomicile
import TaxLaw.CompanyAndInvestorAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw

def formulaScheduleRows (t : FormulaYear × Nat) : List Finding :=
  let x := t.1
  let combined := t.2 ≥ 2
  let old := x.year < 2025
  let ok := formulaReady x
  let f := apportion x
  let r := revenues x.groupAmounts
  let savings := amountOf 2 (x.groupAmounts.filter (·.activity == .charteredSavings))
  let banking := r.savingsOrFinancial-savings
  let denominator := Multistate.gross r
  let qualified := r.agriculture+r.extraction+if old then r.savingsOrFinancial else 0
  let fraction := (f.map (·.exactRatio)).getD ⟨0,0⟩
  let amount := (f.map (·.here)).getD 0
  let claim := fun (b : Bool) => ratioIf (f.isSome && b) fraction.here fraction.total ++
    balanceIf (f.isSome && b) amount
  [claim (codeMethod x == .doubleSales),
   claim (codeMethod x == .equalThree) ++
     instructionIf (ok && codeMethod x == .bySales) "No majority. Apply §25128.7 single sales." ++
     claim (codeMethod x == .bySales) ++ reviewIf f.isNone "Check trade, financial period, farm volumes and required factors.",
   amountIf ok qualified,
   instructionIf old "Four pre-2025 categories.",
   amountIf (ok && old) r.agriculture,amountIf (ok && old) r.extraction,
   amountIf (ok && old) savings,amountIf (ok && old) banking,
   instructionIf (!old) "Only agricultural and extractive activities qualify.",
   amountIf (ok && !old) r.agriculture,amountIf (ok && !old) r.extraction,
   ratioIf ok qualified denominator,
   amountIf ok denominator ++ instructionIf ok "Remove intragroup sales. Count receipts even if excluded by §25137.",
   amountIf ok r.agriculture ++ instructionIf ok "On-farm processing requires unmanufactured form and more than half normally produced.",
   amountIf ok r.extraction ++ instructionIf ok "Production, refining or processing of oil, natural gas or mineral ore.",
   amountIf ok savings,amountIf ok banking,
   instructionIf x.distinctTradeSameDenominators "Distinct apportioning trade with matching factor denominators.",
   reviewIf (old && banking > 0 && !x.pre2025QualifiedFinancialRuleInForce) "Verify MTC formula adoption and operative date.",
   instructionIf combined "Use required membership after any §25110 limitation.",
   ratioIf (combined && ok) qualified denominator,claim combined]

/-- Start with the ordinary company's pre-sourcing business and separately allocated items.
    Nexus factors retain their own scope. Tax uses the income computed by the group formula. -/
structure SourcedCompanyYear where
  firm : Corp.Corporation2025
  formula : FormulaYear
  portfolio : List Multistate.Allocated
  deriving Repr, ToJson, FromJson

def totalSourcedBill (x : SourcedCompanyYear) : Option CompanyTaxes := do
  let p := x.firm
  guard (x.formula.year == 2025 && x.formula.income == p.operatingProfit+p.stateAdjustmentBeforeSourcing &&
    p.nonbusinessHere == 0 && p.nonbusinessElsewhere == 0)
  let y ← apportion x.formula
  let allocated ← x.portfolio.mapM Multistate.allocatedHere
  let home := allocated.sum
  let away := (x.portfolio.map (·.net)).sum - home
  let r ← (Corp.calculate {p with
    state := {p.state with apportionment := .allHere}
    stateAdjustmentBeforeSourcing := y.here - p.operatingProfit
    nonbusinessHere := home, nonbusinessElsewhere := away}).toOption
  return companyTaxLines r

open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def sourcedGroupRule (k : String) (p : SourcedCompanyYear) : Option (Resolution CompanyTaxes) :=
  if ["25101","25128","US:11"].contains k ||
      (k == "25125" && p.portfolio.any (fun a => Multistate.controls a.category == 25125)) then
    (totalSourcedBill p).map (fun v => .onlyWhen true v v)
  else none

theorem sourcedGroup_cases (k : String) (p : SourcedCompanyYear) (v : CompanyTaxes) :
    resolve (sourcedGroupRule k) p = some v ↔ permits (sourcedGroupRule k) p v :=
  prescribed_effect _ _ _

def bankInvestment (intangible : Nat) : SourcedCompanyYear :=
  let c := Cases.company
  ⟨{c with state := {c.state with bankOrFinancial := true}},bankYear 2025,
    [Multistate.holding intangible]⟩

theorem banking_changes_in_2025 :
    ((apportion (bankYear 2024)).map (·.here)) = some 40000 ∧
    ((apportion (bankYear 2025)).map (·.here)) = some 10000 := by decide +kernel

set_option maxRecDepth 80000 in
theorem allocated_gain_changes_both_returns :
    ((totalSourcedBill (bankInvestment 500001)).map
      (fun b => (b.californiaBeforeLoss,b.californiaTax,b.federalBeforeLoss))) = some (30000,3252,196748) ∧
    ((totalSourcedBill (bankInvestment 500000)).map
      (fun b => (b.californiaBeforeLoss,b.californiaTax,b.federalBeforeLoss))) = some (70000,7588,192412) :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
