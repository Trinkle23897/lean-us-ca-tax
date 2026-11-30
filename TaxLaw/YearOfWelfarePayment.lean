import TaxLaw.WelfareFundingBalance

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def contributionToWelfareRows (q : BenefitContributions) : List Finding :=
  let p := q.program
  let a := welfareCostFund q
  let ok := a.isSome
  let on := instructionIf ok
  let sum := fun (f : EmployeePlan.Fund → Nat) => centsIf ok ((a.map f).getD 0)
  let basis := q.centerInCents.bind centerShare
  let income := q.employeeReceipts+q.otherGrossExceptEmployer
  let held := holdsFund p.vehicle
  let contractTest := fun (test : Bool → Bool → Bool → Bool → Bool → Bool) =>
    match p.vehicle with
    | .regulatedAccount ins life renew refund accrual => test ins life renew refund accrual
    | _ => false
  let qualified := contractTest (fun i _ renew refund _ => i && !renew && refund)
  let method := !p.establishedPlan && p.operativeEquivalent
  let serves := !p.employmentRelationship && p.otherServiceRelationship
  [sum EmployeePlan.employerDeduction ++ reviewIf (welfareApplies p && accountLimit q.scope != .outsideSubpart && !ok) "Verify paid contributions, direct costs, net after-tax income and account values.",
   on "Exclusive chapter timing rule.",
   centsIf ok q.employerPaidOtherwiseDeductible,
   sum EmployeePlan.maxCost,
   on "Compute qualified cost.",
   sum (fun r => r.directCostCents+EmployeePlan.allowedAddition r),
   sum (·.directCostCents),
   sum EmployeePlan.allowedAddition,
   sum (·.afterTaxIncomeCents),
   centsIf ok q.directCostExcludingCenter ++ on "Qualified direct benefits include allowable administration.",
   on "Test as if employer provided benefits directly.",
   on "Use cash accounting.",
   on "Benefit timing follows actual or but-for-exclusion employee inclusion.",
   shareIf basis.isSome (basis.getD 0) 6000 ++ on "Allocate in-service basis over 60 months instead of depreciation.",
   instructionIf basis.isSome "Qualifying tangible child care facility primarily serving employees' children.",
   instructionIf q.centerInCents.isSome "Exclude nondepreciable property.",
   instructionIf q.centerInCents.isSome "Exclude property outside the United States.",
   centsIf ok income ++ sum (·.afterTaxIncomeCents),
   centsIf ok q.connectedDeductions,
   centsIf ok (q.fundTax+q.attributableEmployerTax),
   on "Identify fund receipts.",
   centsIf ok q.employeeReceipts,
   centsIf ok 0 ++ on "Employer contributions outside fund gross.",
   on "No item twice.",
   instructionIf ((welfareCarry q).any (· > 0)) "Excess contributions carried.",
   sum (·.paidPlusCarryCents),
   sum EmployeePlan.maxCost,
   centsIf ok ((welfareCarry q).getD 0),
   instructionIf true "Classify plan, benefits and funding vehicle.",
   instructionIf (welfareApplies p) "Welfare benefit fund.",
   instructionIf (p.establishedPlan || method) "Employer plan or equivalent.",
   instructionIf p.providesBenefitThroughFund "Benefits provided through fund.",
   instructionIf (p.governedBy83h || p.governedBy404IgnoringB2 || p.governedBy404A) "Outside welfare benefits.",
   instructionIf p.governedBy83h "§83(h) exclusion.",
   instructionIf p.governedBy404IgnoringB2 "Apply §404 without (b)(2).",
   instructionIf p.governedBy404A "Foreign remuneration deduction applies.",
   instructionIf held "Included vehicle.",
   instructionIf (p.vehicle == .club7Association9OrTrust17) "Listed exempt entity.",
   instructionIf (p.vehicle == .nonexemptOrganization) "Nonexempt trust, corporation or other organization.",
   instructionIf (held && contractTest (fun _ _ _ _ _ => true)) "Covered employer account.",
   instructionIf (!held && contractTest (fun insurer _ _ _ _ => insurer)) "Insurance contract exception.",
   instructionIf (contractTest (fun insurer life _ _ _ => insurer && life)) "§264(a)(1) life policy.",
   instructionIf (qualified && !held) "Nonguaranteed insurer contract exemption.",
   instructionIf qualified "Include reasonable premium stabilization reserve.",
   instructionIf qualified "No guaranteed renewal.",
   instructionIf qualified "Only nonguaranteed refunds or dividends measured independently of employer benefits.",
   instructionIf (qualified && held) "Exception lost without employer receipt or accrual for taxable year of policy-year close.",
   instructionIf method "Apply operative equivalent rule.",
   instructionIf (!p.establishedPlan) "Formal plan absent.",
   instructionIf method "Equivalent contributions or benefits.",
   instructionIf method "Treat as a plan.",
   instructionIf serves "Nonemployee service relationship.",
   instructionIf serves "Treat relationship as employment.",
   instructionIf serves "Service recipient stands in for employer."]
end TaxLaw.CorporateEarningsLaw
