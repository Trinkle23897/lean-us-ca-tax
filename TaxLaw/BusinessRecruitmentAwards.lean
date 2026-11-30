import TaxLaw.CompanyCreditAssignmentTerms

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

structure JobsAgreement where
  budget : CompetesYear
  vote : Committee
  terms : Milestones
  newOrRetainedJobs : Nat
  payAndFringeBenefits : Nat
  inStateCapital : Nat
  stateAndLocalAid : Nat
  incentivesElsewhere : Nat
  yearsCommitted : Nat
  benefitToState : Nat
  proposedRelocation : Bool
  cityWithinCounty : Bool
  stagedCredit : Bool
  projectedClaims : Nat
  actualClaims : Nat
  deriving Repr, FromJson, ToJson

/-- The agreement uses the enacted joint pool after the contractor reduction,
    including past deficits and the permitted discretionary restoration. -/
def competedCredit (p : JobsAgreement) : Option Monitoring := do
  let pool ← competesBudget p.budget
  let a := committeeAction p.vote
  guard (pool.noticePeriodOver && a.1 &&
    (p.terms.approvedTaxRecaptureThisYear == 0 || a.2.1) &&
    p.budget.fiscalStart ≤ p.terms.yearBeginning)
  afterAgreement {p.terms with jointPool := pool.combinedPool}

def goBizAgreementRows (corp : Bool) (x : JobsAgreement) : List Finding :=
  let c := x.terms
  let fy := x.budget.fiscalStart
  let k := competedCredit x
  let proposed := (competesBudget x.budget).isSome
  let ok := k.isSome
  let check := instructionIf proposed
  let due := instructionIf ok
  let area := c.inPriorityArea
  let recapture := k.any (·.addedTax19051 > 0)
  let labor := instructionIf (proposed && fy ≥ 2023)
  let moved := instructionIf (proposed && fy ≥ 2023 && x.proposedRelocation)
  [stateCreditBasis corp ++ optionalAmount (k.map (·.earned.earned)) ++ reviewIf (!ok) "Check notice, meeting, agreement, budget, applicable years and award size.",
   amountIf ok c.allocatedToTaxpayer,
   countIf proposed x.newOrRetainedJobs,
   amountIf proposed x.payAndFringeBenefits,
   amountIf proposed x.inStateCapital,
   instructionIf (proposed && area) "Consider unemployment or poverty by US Census.",
   amountIf proposed x.stateAndLocalAid,
   amountIf proposed x.incentivesElsewhere,
   countIf proposed x.yearsCommitted,
   amountIf proposed x.benefitToState,
   check "Weigh strategic importance statewide, regionally and locally.",
   check "Evaluate expansion opportunities.",
   balanceIf proposed (Int.ofNat x.benefitToState-Int.ofNat c.allocatedToTaxpayer),
   instructionIf (proposed && fy ≥ 2018) "Consider employee training opportunities.",
   due "Require prescribed written terms.",
   countIf ok c.yearBeginning ++ due "Specify covered years, minimum compensation and job retention.",
   due (if x.stagedCredit then "Incremental milestones." else "Full allocation upon approval."),
   due "Committee may recapture for nonperformance.",
   check "Use designated agencies.",
   instructionIf (constituted x.vote) "Committee under §18410.2.",
   check "GO-Biz is the Governor's Office of Business and Economic Development.",
   check "GO-Biz administration.",
   instructionIf (proposed && area) "Priority project.",
   check "Negotiate terms.",
   check "Submit for §18410.2 approval.",
   due "Report approved terms to FTB.",
   instructionIf recapture "Notify FTB of approved recapture.",
   due "Publish award details online.",
   due "Identify recipient by name.",
   amountIf ok x.inStateCapital,
   countIf ok x.newOrRetainedJobs,
   amountIf ok c.allocatedToTaxpayer,
   amountIf recapture c.approvedTaxRecaptureThisYear,
   due (if x.cityWithinCounty then "Report primary city." else "Report county of unincorporated location."),
   instructionIf (ok && area) "Publish priority designation.",
   check "Assess whether the credit helps create in-state jobs otherwise unlikely.",
   check "May assess solvency and expansion financing.",
   check "May examine legal compliance.",
   check "May examine litigation.",
   check "May review fees paid for application services.",
   moved "May consider relocation from states with specified laws.",
   moved "Check repeal of sexual orientation, gender identity or expression protections.",
   moved "Check authorization or mandate of specified discrimination.",
   moved "Check antidiscrimination exemptions.",
   moved "Check interference with reproductive choice.",
   labor "May evaluate treatment of the workforce.",
   labor "Consider training, career ladders and apprenticeship pathways for nonsupervisors.",
   labor "Consider joint labor-management support.",
   labor "Compare full-time share with temporary, part-time and contracted labor.",
   labor "Consider safety record and labor-law violations.",
   check "Consider additional administration factors.",
   instructionIf (fy == 2022) "Emergency APA authority for relocation and workforce factors.",
   instructionIf (fy == 2022) "Emergency rules discretionary.",
   due "FTB monitoring responsibilities.",
   instructionIf (ok && !c.small) "Review all records for compliance.",
   instructionIf (ok && c.small && c.FTBfindsReviewNeeded) "Discretionary small-business review.",
   instructionIf (k.any (·.tellGOBizDetails)) "Notify GO-Biz with grounds of possible breach despite §19542.",
   awardUse (k.map (·.current)) (some 6),
   optionalAmount (k.map (·.addedTax19051)) ++ instructionIf recapture "Add tax in determination year and assess under §19051."]

def competedAnnualRows (corp : Bool) (x : JobsAgreement) : List Finding :=
  let c := x.budget
  let b := competesBudget c
  let good := b.isSome
  let fy := c.fiscalStart
  let report := 2013 ≤ fy && fy ≤ 2034
  let check := instructionIf good
  let corporateOnly := if corp then [check "Agreement cannot alter assignment rights under §23663."] else []
  goBizAgreementRows corp x ++
  [optionalAmount (b.map (·.combinedPool)),
   amountIf good (basePool fy),
   amountIf good c.precedingUnallocated,
   amountIf good c.recaptured,
   amountIf good c.trimFor750MillionEstimate ++ check "Finance, FTB and CDTFA apply the joint $750m constraint including §6377.1.",
   countIf good (min 30 (c.approvedShorterPeriod.getD 30)) ++ instructionIf (good && !b.any (·.noticePeriodOver)) "Hold until budget and appropriations notice period ends.",
   amountIf good 0 ++ check "Nonnegative estimate floor.",
   amountIf (good && fy ≥ 2015) c.estimated23636AB,
   optionalAmount (b.map (·.nextDeficit)),
   check "Maintain reductions if sunset extended.",
   amountIf good c.jointDiscretionaryIncrease ++ amountIf good 25000000,
   check "Increase intended to mitigate contractor reduction.",
   optionalAmount ((b.filter (·.smallBusinessQuarterReserved)).map (fun v => v.combinedPool / 4)),
   optionalAmount (b.map (·.maximumOneTaxpayer)),
   check "GO-Biz may use APA emergency regulations."] ++ corporateOnly ++
  [check "Agreement must comply with law at execution.",amountIf report x.projectedClaims,
   amountIf report x.actualClaims ++ instructionIf report "Annual FTB comparison to budget committee by March 1." ++
     instructionIf (report && x.actualClaims < x.projectedClaims) "Identify options to increase claims.",
   instructionIf true "§19542 confidentiality.",instructionIf true "FTB and GO-Biz may exchange administration information.",
   dateIf true ⟨2035,12,1⟩]

def negotiatedJobs (requested : Nat) : JobsAgreement :=
  ⟨competesExample 0,meeting false,⟨2025,true,true,154000000,requested,125000,true,false,false,0,110000⟩,
    200,12000000,180000000,25000,0,6,31000000,true,false,true,121000000,119000000⟩

theorem joint_pool_controls_milestones :
    (competedCredit (negotiatedJobs 30800000)).map (·.current.carried) = some 15000 ∧
    competedCredit (negotiatedJobs 30800001) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
