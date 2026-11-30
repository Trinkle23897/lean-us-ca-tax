import TaxLaw.WhenDeferralsAreBroken

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def deferredAssetsRows (q : BrokenPlan) : List Finding :=
  let ok := (planDue q).isSome
  let sums := q.assets.filterMap propertyIncome
  let extra := (sums.map PropertyCharge.additionalTransfer).sum
  let taxPaid := (sums.map PropertyCharge.employerPaymentAlsoTaxedAndNondeductible).sum
  let gross := propertyAmount q
  let entities : List Protection := q.assets.filterMap (fun z => match z.setAside with | .restricted p => some p | _ => none)
  let triggers : List FinancialRestriction := q.assets.filterMap (fun z => match z.setAside with | .financial p => some p | _ => none)
  let offshore : List Reserve := q.assets.filterMap (fun z => match z.setAside with | .offshore p => some p | _ => none)
  let reserve := fun (test : Reserve → Bool) => countIf ok (offshore.filter test).length
  let financial := fun (test : FinancialRestriction → Bool) => countIf ok (triggers.filter test).length
  let status := fun (test : Protection → Bool) => countIf ok (entities.filter test).length
  let on := ok && gross > 0
  let up := ok && taxPaid > 0
  let person := q.participant.arrangement
  let plan := instructionIf (person == .deferral)
  let leave := fun (b : Arrangement) => instructionIf (person == b) "Exclude this arrangement under §409A(d)."
  [reserve (fun z => (reservedAbroad z).any hasReached) ++ plan "Offshore trust or equivalent triggers §83 notwithstanding creditor access.",
   reserve (fun z => (reservedAbroad z).any hasReached && z.assetsOrArrangementInitiallyAbroad),
   reserve (fun z => (reservedAbroad z).any hasReached && !z.assetsOrArrangementInitiallyAbroad),
   reserve (·.assetsInForeignJurisdictionOfSubstantiallyAllServices),
   financial (fun z => (linkedToHealth z).any hasReached) ++ plan "Use earlier health-trigger date.",
   financial (fun z => z.planFirstProvidedFinancialHealthTrigger.isSome),
   financial (fun z => z.assetsFirstRestrictedDueToHealth.isSome),
   plan "General creditor access immaterial.",
   status (fun z => protectedAssets z == some true),
   status (fun z => protectedAssets z == some true && z.assetsReservedOrTransferredForEmployee && !z.setAsideBeforeRestrictedPeriod && restrictedPeriod z.status == some true),
   status (fun z => protectedAssets z == some true && z.termsRestrictOrAssetsRestrictedForEmployeeInConnectionWithPeriodOrSimilarMeasure),
   plan "Prior set-aside escapes only new funding test. §83 reaches period-linked restrictions despite creditor access.",
   status (fun z => restrictedPeriod z.status == some true),
   status (fun z => z.status.atRisk430i),
   status (fun z => z.status.sponsorDebtorTitle11OrSimilar),
   status (fun z => z.status.termination.any (duringTermination z.status.day)) ++ plan "One year starting six months before underfunded termination.",
   amountIf up taxPaid,
   instructionIf up "Include employer payment in premium interest calculation.",
   shareIf up taxPaid 5,
   amountIf up 0,
   plan "Restricted funding requires an applicable covered employee.",
   status (fun z => coveredAtTime z.employee),
   plan "Includes covered employee of sponsor.",
   plan "Includes covered employee of sponsor's controlled group.",
   status (fun z => coveredAtTime z.employee && z.employee.formerEmployee),
   status (fun z => z.employee.asDescribed162m3 || z.employee.underExchangeAct16a),
   amountIf ok extra,
   amountIf on gross,
   instructionIf on "Include asset-based premium interest once with aggregate interest.",
   shareIf on gross 5,
   plan "Reconstruct related underpayments from later of first deferral or vesting plus one rate point.",
   plan "Earlier independent inclusion intact. Exclude amounts already included from later income.",
   plan "Apply statutory definitions.",
   plan "Nonqualified compensation deferral.",
   instructionIf ([Arrangement.qualified219g5OtherThanAiii,.eligible457b,.excess415m].contains person) "Qualified employer plan exception.",
   leave .bonaFideVacationSickLeaveCompTimeDisabilityOrDeath,
   instructionIf true "Qualified means one of the three employer plan classes.",
   leave .qualified219g5OtherThanAiii,
   leave .eligible457b,
   leave .excess415m,
   plan "Include individual agreements and arrangements.",
   plan "Future substantial service condition establishes forfeiture risk.",
   amountIf ok (vestedAmount q) ++ plan "Includes actual and notional earnings.",
   plan "Apply §414(b),(c) aggregation subject to regulations.",
   leave .sole83iStockElection,
   plan "Apply implementing rules.",
   plan "Regulations determine deferred amounts for defined benefit arrangements.",
   plan "Regulations govern ownership, control and asset changes.",
   plan "Exemption rules require no improper deferral and no effective creditor insulation.",
   plan "Apply regulatory financial health definition.",
   plan "Disregard forfeiture risk when required by regulations."]

def deferredPayRules (p : BrokenPlan) := requirementsOfDeferral p ++ deferredAssetsRows p

theorem failure_and_property_tax_compared :
    amount409 false (deferredOfficer 14) = some (30000,6000) ∧
    amount409 true (deferredOfficer 14) = some (30000,1500) ∧
    amount409 false withAssets = some (25000,5000) ∧
    amount409 true withAssets = some (25000,1250) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
