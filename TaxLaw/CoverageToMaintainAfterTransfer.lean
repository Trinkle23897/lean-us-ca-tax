import TaxLaw.HealthTransfersFromPensions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan

def careTransferRows (q : PensionAssetsMoved) : List Finding :=
  let x := q.facts
  let f := x.thisYear
  let t := q.period
  let h := q.health
  let l := q.life
  let ok := compliantCareTransfer q
  let charge := unreimbursedAssets q
  let reimburse := charge.isSome && !(earlyAssetReturn q && t.equivalentTransferredBackByFifthYear)
  let spent := x.usedForEligibleLiabilities
  let expenses := x.requested+x.attributableIncome
  let rule := instructionIf ok
  let collective := q.route == .bargained
  let ordinary := ok && !collective
  let low := smallerAssetTransfer q
  let multiple := q.multiemployerModifiedTestsEstablished.isSome
  let liability := fun (r : CareLiability) => r.cashDirectAndAdministrationExcludingKey
  [amountIf ok x.requested ++ reviewIf (!ok) "Resolve dates, qualified excess, vesting, single transfer, account use and guaranteed coverage.",
   rule "Transfer alone preserves §§401(a) and 501(a) trust status.",
   amountIf ok 0,
   rule "No prohibited original transfer.",
   amountIf ok 0 ++ rule "No original §4980 reversion.",
   rule "No §4975 prohibited transaction.",
   rule "Employer deduction limits apply.",
   rule "Apply transfer tests.",
   amountIf ok x.requested,
   rule "Defined benefit excess paid to plan health or life account.",
   rule "Lawful transfer.",
   rule "Require all protective conditions.",
   amountIf ok spent,
   rule "Require immediate nonforfeitability.",
   instructionIf (costsGuaranteed q) "Applicable cost floor protected.",
   rule "Combine health and life as a single annual transfer.",
   optionalAmount (qualifiedCareBudget q),
   dateIf true ⟨2032,12,31⟩,
   amountIf ok expenses ++ rule "Use for permitted non-key retiree benefit periods directly or through reimbursement.",
   optionalAmount charge,
   instructionIf charge.isSome "Return unused assets and allocable earnings to pension.",
   amountIf charge.isSome 0,
   centsIf reimburse (20*charge.getD 0),
   rule "Exhaust transferred assets and income first.",
   rule "Vest as if termination immediately before transfer or separation within preceding year.",
   amountIf ordinary (costFloor x) ++ instructionIf (originalCareProvider t) "Qualifying 2005 provider may use bargained annual test.",
   shareIf (ok && h.covered > 0) (liability h) h.covered ++ shareIf (ok && l.covered > 0) (liability l) l.covered,
   amountIf ok (liability h+liability l),
   amountIf ok (liability h) ++ amountIf ok (liability l),
   rule "Do not reduce cost floor for earmarked amounts.",
   rule "Use same basis without actual transfer.",
   countIf ok h.covered ++ countIf ok l.covered,
   rule "May split health by Medicare eligibility and life by age 65 attained at any time.",
   countIf ok (maintenanceHorizon q) ++ amountIf ok x.highestOverlappingRequired,
   rule "Apply regulatory safeguards against coverage reductions.",
   amountIf (ordinary && lowerCostInstead t) t.permittedCoverageReductionTakenAsCostReduction ++ rule "Count cost relief as equivalent coverage reduction going forward.",
   ratioIf (lowerCostInstead t) t.priorYearQualifiedRetireeHealthLiabilities t.priorYearEmployerGross,
   rule "Apply employer restrictions throughout title.",
   rule "Deny listed deductions.",
   amountIf ok x.requested,
   amountIf ok spent,
   amountIf ordinary (min q.directOtherLiabilitiesPaid (expenses-spent)),
   amountIf ordinary expenses,
   amountIf ordinary spent,
   instructionIf ordinary "No employer contribution to health account or welfare fund for transfer-funded liabilities.",
   rule "Apply definitions.",
   rule "Test current retiree liabilities.",
   amountIf ordinary (liability h+liability l),
   rule "Treat benefits as directly provided.",
   rule "Apply cash accounting.",
   rule "Time benefits under §419(c)(3)(B).",
   optionalAmount (targetLiability .annual h) ++ optionalAmount (targetLiability .annual l),
   amountIf ordinary h.segregatedAssetsBeforeTransfer ++ amountIf ordinary l.segregatedAssetsBeforeTransfer,
   amountIf ordinary h.presentValue ++ amountIf ordinary l.presentValue,
   rule "Limit applicable retirement health coverage.",
   rule "Entitled before transfer to retiree health and pension benefits.",
   rule "Include spouses and dependents.",
   rule "Retiree group-term policy within §79 exclusion with prior coverage and pension entitlement.",
   rule "Exclude §416(i)(1) key employees from liability and cost.",
   optionalAmount (currentFundingCeiling q),
   amountIf true (value f),
   amountIf true f.netMarket,
   amountIf true f.netStatutory,
   shareIf true (fundingThreshold q*f.targetAndNormalCost) 100,
   rule "§401(h) health account.",
   rule "Separate account for qualifying life premiums.",
   amountIf ok (value f-x.requested) ++ rule "Exclude transferred assets under §§420,430,433.",
   instructionIf multiple "Multiemployer modifications.",
   instructionIf multiple "All maintaining employers together.",
   reviewIf (multiple && q.multiemployerModifiedTestsEstablished != some true) "Apply Secretary's special multiemployer funding adjustments.",
   ratioIf low 110 100 ++ shareIf low (7*value f) 400,
   instructionIf (wellFunded x.previous.1 && wellFunded x.previous.2) "Strictly above 110% on a valuation date in each preceding plan year."]
end TaxLaw.CorporateEarningsLaw
