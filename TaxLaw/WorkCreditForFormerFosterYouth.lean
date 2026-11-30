import TaxLaw.WorkingCreditOnEachReturn

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def formerFosterRows (q : BenefitFilings) : List EstimateLine :=
  let x := q.work
  let n := ParentLaw.fosterCount x
  let eligible := (computedWork q).isSome && ParentLaw.allowedCA x &&
    ParentLaw.tableCA x > 0 && FilingCredit.effectiveBp q.budget > 0
  let people := [(x.primaryAge,x.primaryPlacement),(x.eligibleSpouseAge.getD 0,x.spousePlacement)]
  let history := people.any (fun p => p.2.any (PersonalCredit.historyOK ∘ FilingCredit.placement))
  let fromAgency := fun a => people.any (fun p => p.2.any (fun place => place.agency == a))
  let county := fromAgency (.countyWelfareOrProbation true)
  let tribe := fromAgency (.tribeOrganizationOrConsortium true true)
  let verify := FilingCredit.fosterVerification q.approvalToProvidePlacement (eligible && n > 0)
    q.placementDataNeeded q.obtainedData q.useDirectlyConnected
  let reporting := FilingCredit.reporting .foster
  [creditAmount25 q .foster,creditFactor25 q,baseLine true (indexed25 1154)] ++
    reductionRows q n ++
  [baseLine (!q.budget.authorized) 0,
   taxLine true "Test each claimant separately.",
   [clause eligible False (.count n)],
   taxLine eligible "California earned income credit allowed before proration.",
   taxLine (people.any (fun p => 18 ≤ p.1 && p.1 ≤ 25)) "At least one spouse aged 18–25.",
   taxLine history "Qualifying placement at or after age 13 by agreement or order.",
   baseLine true 25000,
   taxLine (county || tribe) "Title IV-E agency.",
   taxLine county "County administering foster care or probation department.",
   taxLine tribe "California lands and tribal administration agreement.",
   taxLine verify.dssMustProvideNecessaryDataToFTB "DSS must provide necessary data to FTB." ++
    taxLine verify.receivedDataConfidential "Keep received data confidential." ++
    taxUnless verify.receivedDataConfidential verify.proposedUsePermittedByThisPurposeTest "Deny unrelated use.",
   taxLine verify.exploreLawfulAlternativesWithFTB "DSS and FTB must explore lawful alternative verification.",
   taxLine verify.mustSeekNecessaryApprovals "DSS must seek approvals and waivers."] ++
    regulations25 q .foster ++
  [offset25 q .foster,welfare25 q .foster true,welfare25 q .foster false,
   alienProvision q .foster,taxLine true "Measure poverty among young adults formerly in foster care annually.",
   annualReport .foster .claimReturns,annualReport .foster .averageCredit,
   reportTo .foster ++ taxLine reporting.explicitGovCode9795 "Observe Government Code §9795.",
   taxLine reporting.reportDisclosureException19542 "Reporting disclosure excepted from §19542."]

def fosterAt26 : BenefitFilings :=
  let x := earnedWithSavings 4814
  {x with work := {x.work with eligibleSpouseAge := some 26}}

set_option maxRecDepth 20000 in
theorem households_post_each_refund :
    ((settlement (earnedWithSavings 4814) .earned).map distributeOne) = some ⟨400,150,84⟩ ∧
    ((settlement (earnedWithSavings 4814) .young).map distributeOne) = some ⟨0,0,1189⟩ ∧
    ((settlement (earnedWithSavings 4814) .foster).map distributeOne) = some ⟨0,0,2378⟩ ∧
    netWorkRefund fosterAt26 = some 2462 := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
