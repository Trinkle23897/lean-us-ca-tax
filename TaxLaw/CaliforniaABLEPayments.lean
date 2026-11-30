import TaxLaw.PlanAndBeneficiaryTaxes
import TaxLaw.AbleProgram

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure CalAbleReport where
  terms : ExclusionLaw.DisabilityPlan
  plannedCash : ExclusionLaw.AbleCash
  draw : Savings.ABLE
  reports : ExclusionLaw.DisabilityRecord
  legislative : Option ExclusionLaw.RaisedLimit
  deriving Repr, ToJson, FromJson
def statutoryABLE (co : Bool) (x : CalAbleReport) : List Finding :=
  let a := x.draw
  let tax := ExclusionLaw.abilityProgram true x.terms
  let ok := tax.isSome && a.year == 2025
  let pay := if ok then ExclusionLaw.disabledDraw true a else none
  let p := x.plannedCash
  let contribution := ok && a.year == p.year && (ExclusionLaw.qualifiesCash p == some true)
  let usable := p.source matches .employeeExcess
  let written := ExclusionLaw.submitted true x.reports
  let yes := instructionIf ok
  let plan := x.legislative.bind ExclusionLaw.by2030
  let program := instructionIf true "Under §41 count newly eligible accounts attributable to the age increase."
  [optionalAmount (pay.map (·.taxableEarnings)) ++ reviewIf pay.isNone "Check eligibility, expenses and 2025 draw.",
   yes "Use modified §529A(a).",yes "Qualified program exempt from Parts 10 and 11.",
   countIf ok (tax.getD 0) ++ yes "Unrelated business income remains taxable.",
   optionalAmount (pay.map (·.additionalTax)) ++ ratioIf ok 25 1000,
   yes "Copy the report to the FTB at the same time and in the prescribed manner." ++
      reviewIf (ok && !written) "Requested notice, disclosure or report is defective.",
   yes "Program may accept a beneficiary residing outside the sponsor state.",
   yes "Use amended notice requirements and disregard contracting-state category.",
   yes "Apply revised family-member and Social Security reporting references.",
   amountIf contribution p.amount ++ instructionIf (contribution && usable) "Worker increase after annual base allowance.",
   countIf ok 26 ++ instructionIf ok "Onset threshold increases to 46 for taxable years starting in 2026."] ++
   (if co then [program] else [program,instructionIf true "Encourage private savings to fund disability needs.",
      countIf plan.isSome ((plan.map Prod.fst).getD 0),
      dateIf true ⟨2030,1,1⟩ ++ reviewIf (plan.any (!·.2)) "Treasurer report count, certification or deadline needs attention."]) ++
   [instructionIf true "State adoption of the revised cash and excess limits begins in 2026."]
def disabilityFigures : CalAbleReport :=
  ⟨⟨true,true,true,true,2,true,true⟩,ExclusionLaw.extraContribution true,ExclusionLaw.remainingExpense false,
   .treasuryReport true true,some (ExclusionLaw.ageReport 1)⟩
theorem state_and_federal_increase_for_able :
    (ExclusionLaw.disabledDraw true disabilityFigures.draw).map (·.additionalTax) = some 10 ∧
    (ExclusionLaw.disabledDraw false disabilityFigures.draw).map (·.additionalTax) = some 40 ∧
    ExclusionLaw.qualifiesCash (ExclusionLaw.extraContribution false) = some false ∧
    Savings.onset 2025 26 = false ∧ Savings.onset 2026 45 = true :=
  by refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
