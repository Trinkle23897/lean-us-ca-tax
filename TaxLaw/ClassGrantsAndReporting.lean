import TaxLaw.InvestmentsAndWithdrawals530

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def classGrantRows (x : AccountMovements) : List EstimateLine :=
  let q := x.generalRequest
  let p := q.2
  let funded := ProtectedLaw.fundingSource q.1
  let applies := growthYear x && p.year==x.day.year && p.date.stamp≤x.day.stamp
  let r := ProtectedLaw.proRataGeneral q
  let ok := applies && r.isSome
  let amount := fun (n : Nat) => [clause ok False (.fractionalDollars n 100)]
  let group := match p.group with
    | .all => 0 | .states => 1 | .birthYears => 2 | .designatedArea _ => 3
  let area := match p.group with | .designatedArea n => n | _ => 0
  [taxLine applies "Qualified general contributions",amount (r.getD 0),
   taxLine (applies && p.secretaryFromEligibleFunder) "Secretary payment",
   taxLine (applies && p.matchingAccountUnder18AtYearEnd) "Qualified class member",
   [clause ok False (.fractionalDollars p.fundingCents (100*p.count))],
   amount p.fundingCents,numbers ok p.count,
   taxLine ok "General funding contribution",taxLine funded "Qualified funder",
   taxLine (q.1 == .government170c1 false || q.1 == .indianTribalGovernment) "Qualified government",
   taxLine (q.1==.exempt501c3) "Exempt 501(c)(3) funder",
   taxLine (Redress.specific p.group) "Designate class",
   numbers ok p.count,numbers (ok && group==0) p.count,
   numbers (ok && (group==1 || group==3)) p.count,numbers (ok && group==2) p.count,
   numbers (applies && area≥5000) area]

def dueForTransfer (x : AccountMovements) : Option Nat :=
  (reporting530 false x).bind
      (·.receivingTrusteeToSecretaryBeneficiaryDetailsTrusteeAccountAndRoutingDetailsPlusRequiredInfoDueOrdinal?)

def trusteeRows (x : AccountMovements) : List EstimateLine :=
  let account := held530 x
  let g := growthYear x
  let secretary := account && x.opening.createdBySecretary
  let r := countMinors x
  let paid := r.getD ⟨0,0,0⟩
  let report := reporting530 false x
  let extra := report.any (·.specifyAmountAndSource)
  let due := dueForTransfer x
  let item := taxLine report.isSome
  let details := taxLine due.isSome
  [taxLine secretary "Secretary selects trustee considering three criteria",
   taxLine secretary "Regulatory compliance and reliability",taxLine secretary "Customer service",
   taxLine secretary "Costs to account or beneficiary",
   taxLine account "Omit 408(k),(p)" ++ taxLine g "Omit 408(d),(i) during growth",
   taxLine account "Modify custodial reference under 408(h)",taxLine g "Outside other IRA limits",
   taxLine account "Separate IRA aggregation under 408(d)(2)",
   baseLine r.isSome paid.under4973b,
   baseLine r.isSome (paid.countedUnderAnnualLimit-annualChildCap x),
   baseLine r.isSome x.priorExcess, baseLine r.isSome x.repaidByExtendedFilingDeadline,
   item "Report to Secretary and beneficiary" ++ missingEstimate (g && report.isNone) "Reconcile trustee report age and year",
   item "Contributions" ++ taxLine extra "Disclose contributor and amount",
   item "Distributions including rollovers",item "Account value",item "Investment in contract",item "Other required matters",
   numbers due.isSome (due.getD 0),details "Beneficiary identification",details "Trustee identification",
   details "Account number",details "Routing number",details "Additional information",
   taxLine (account && !g) "Reports under subsection (i) cease"]

def childAccount530A (x : AccountMovements) :=
  opening530 x ++ contribution530 x ++ distribution530 x ++ classGrantRows x ++ trusteeRows x

def trustSignal (cents : Nat) :=
  let x := lateMinor 5025
  reporting530 true {x with report := {x.report with paymentCents := cents}}

def possessionPilot (adopt : Bool) : PilotChoice :=
  ⟨{(ProtectedLaw.filingDay 14) with underPossessionMirrorCode := true},adopt⟩

theorem grant_and_report_boundaries :
    (trustSignal 2500).map (·.specifyAmountAndSource) = some false ∧
    (trustSignal 2501).map (·.specifyAmountAndSource) = some true ∧
    pilotPaid530 (possessionPilot false) = none ∧
    (pilotPaid530 (possessionPilot true)).isSome ∧
    ProtectedLaw.proRataGeneral (ProtectedLaw.district 4999) = none ∧
    ProtectedLaw.proRataGeneral (ProtectedLaw.district 5000) = some 2500 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
