import TaxLaw.CoverageToMaintainAfterTransfer

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan

def laterCareRows (q : PensionAssetsMoved) : List Finding :=
  let x := q.facts
  let e := q.route != .annual && q.multiemployerModifiedTestsEstablished.isNone
  let t := q.period
  let u := e && q.route == .bargained
  let f := e && !u
  let st := earlyAssetReturn q
  let required := capitalRestoration q
  let refill := required.any (· > 0)
  let accelerated := st && t.deficitAtFinalOriginalValuation && t.lastYear < 2025
  let endGate := t.lastYear < 2025 && 2025 < t.lastYear+5
  let bargained := instructionIf u
  let budget := qualifiedCareBudget q
  let annual := t.firstYear == q.transferYear
  let on := e && compliantCareTransfer q
  [instructionIf e "Elect one non-multiemployer alternative for the year.",
   instructionIf f "Qualified future route.",
   instructionIf u "Bargained route.",
   instructionIf on "Treat as qualified transfer with statutory modifications.",
   instructionIf e "Apply alternative definitions.",
   amountIf on x.requested,
   optionalAmount ((currentFundingCeiling q).filter (fun _ => e)),
   amountIf (e && budget.isSome) (budget.getD 0),
   countIf e (maintenanceHorizon q),
   instructionIf (on && u) "Special bargained requirements met.",
   ratioIf e (fundingThreshold q) 100,
   bargained "No 110% exception.",
   optionalAmount required,
   amountIf refill (required.getD 0) ++ instructionIf refill "Restore funding by employer contribution.",
   amountIf refill (required.getD 0) ++ instructionIf refill "Alternatively restore from benefit account.",
   amountIf on (budget.getD 0),
   amountIf (on && f) (budget.getD 0),
   amountIf (on && f && annual) (budget.getD 0-t.laterReasonableLiabilities.sum),
   amountIf (on && f) t.laterReasonableLiabilities.sum,
   amountIf (on && u) x.reasonableRetireeEstimate ++ bargained "Limit by agreement and GAAP estimate over coverage period.",
   instructionIf (e && costsGuaranteed q) "Alternative maintenance test met.",
   countIf f (t.firstYear+maintenanceHorizon q-1) ++ amountIf f t.minimumCostsEstablished,
   amountIf u t.requiredBargainedAnnualAveragePerCovered,
   instructionIf (f && t.meetsPre1999MaintenanceElection) "Separate health or life election to meet pre-1999 maintenance test each year.",
   amountIf u t.minimumCostsEstablished ++ bargained "Average agreement cost per covered recipient.",
   instructionIf (on && u) "Eligible bargained transfer.",
   instructionIf (u && t.agreementCoversTransferAndWrittenNoticeDelivered) "Agreement covers transfer.",
   instructionIf (u && t.agreementCoversTransferAndWrittenNoticeDelivered) "Prior written notice to each employee organization.",
   ratioIf (u && originalCareProvider t) t.retireeCosts2005OfEmployerOrPredecessor t.grossReceipts2005,
   bargained "Use funds and earnings only for non-key agreement liabilities during permitted period.",
   amountIf true q.earlierTransfersSameLiabilities,
   bargained "Special employer deductions.",
   bargained "No residual outside-cost disallowance under subsection (d)(1)(C).",
   bargained "Permit corresponding contributions under §419A(f)(5)(A) collective-fund limits disregarding §404.",
   bargained "Regulatory coordination prevents duplicated deductions.",
   countIf (f && budget.isSome) (t.lastYear+1-t.firstYear),
   bargained "Apply agreement definitions.",
   countIf u (maintenanceHorizon q),
   bargained "Limit by covered retiree's remaining life and covered spouse or dependents for health.",
   bargained "Also cap by agreement coverage fixed at transfer.",
   amountIf u (q.health.presentValue+q.life.presentValue),
   optionalAmount ((targetLiability .bargained q.health).filter (fun _ => u)) ++ optionalAmount ((targetLiability .bargained q.life).filter (fun _ => u)),
   bargained "Exclude key employees from liabilities and average employer cost.",
   bargained "Agreement health coverage.",
   bargained "Include qualifying retirees with pretransfer benefit rights and pension and their spouses and dependents.",
   instructionIf (u && t.qualifiedFutureRetireesIncludedByAgreement) "Include specified future retirees and families entitled under agreement.",
   bargained "Agreement life coverage.",
   bargained "Applicable life benefit of covered retiree.",
   instructionIf (u && t.qualifiedFutureRetireesIncludedByAgreement) "Include specified future retiree life awards.",
   bargained "Group health or group-term life arrangement maintained under collective agreement.",
   countIf st t.effectiveCalendarYear,
   optionalAmount ((unreimbursedAssets q).filter (fun _ => st)) ++ instructionIf st "Return unused assets reasonably promptly. Equivalent retransfer by fifth year removes §4980 charge despite §401(h)(1).",
   countIf st (maintenanceHorizon q),
   ratioIf (st && t.firstYear ≤ 2025 && 2025 ≤ t.lastYear) 100 100,
   countIf accelerated 5,
   ratioIf (accelerated && required.isSome) ((maintenanceRate2025 q).getD 0) 100,
   instructionIf (accelerated && endGate && required.isNone) "120% recovery in first four years ends extended obligation.",
   countIf st t.firstYear ++ countIf st t.lastYear,
   instructionIf true "Disregard §430(h)(2)(C)(iv) stabilization."]

def transferredRetireeAssets (q : PensionAssetsMoved) := careTransferRows q ++ laterCareRows q

def retirementMoved (extra : Nat) : PensionAssetsMoved :=
  let x := protectBenefits extra
  let t : LongFundingTerms := ⟨2025,2025,[],false,1600,false,0,0,0,false,3000000,40000,0,
    x.thisYear,none,0,false,false,false⟩
  ⟨.annual,x,⟨40000,25,250000,1000000⟩,⟨0,0,0,0⟩,t,0,2700,none,⟨2025,7,12⟩,true⟩

def legacyCareTransfer (remaining : Nat) : PensionAssetsMoved :=
  let x := retirementMoved 0
  let y : FundingYear := ⟨remaining,remaining,1000000⟩
  let t := {x.period with
    firstYear := 2020, lastYear := 2022, laterReasonableLiabilities := [30000,30000]
    maintenanceValuation := y,terminationElectionByEnd2021 := some ⟨2021,6,29⟩
    effectiveCalendarYear := 2022, deficitAtFinalOriginalValuation := true}
  {x with
    route := .future, period := t, transferOn := ⟨2020,7,12⟩
    facts := {x.facts with thisYear := ⟨1290000,1290000,1000000⟩, requested := 90000}}

theorem one_dollar_loses_small_transfer :
    compliantCareTransfer (retirementMoved 0) ∧
    unreimbursedAssets (retirementMoved 0) = some 2500 ∧
    !compliantCareTransfer (retirementMoved 1) := by decide +kernel

theorem special_election_recovery :
    compliantCareTransfer (legacyCareTransfer 1090000) ∧
    capitalRestoration (legacyCareTransfer 1090000) = some 30000 ∧
    capitalRestoration (legacyCareTransfer 1200000) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
