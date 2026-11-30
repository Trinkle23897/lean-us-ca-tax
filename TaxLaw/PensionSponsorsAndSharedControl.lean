import TaxLaw.QualificationThroughCoverage
import TaxLaw.PortableTrustRules

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

structure EmployerRelationships where
  maintainsPredecessorPlan : Bool := false
  predecessorMonths : Nat := 0
  allowedByRegulation : Nat := 0
  sponsor : RetirementLaw.Sponsor := .other
  corporate1563 : Bool := false
  commonControl : Bool := false
  bothChurchEligible : Bool := false
  fundingBP : Nat := 0
  operationalManagement : Bool := false
  nonqualifiedChurchAndListedCounterpart : Bool := false
  controlledDirectorsBP : Nat := 0
  jointElection : Bool := false
  separateElectionChurchAndOther : Bool := false
  churchSponsorOrPrincipalBenefitsEntity : Bool := false
  primarilyUnrelatedBusiness : Bool := false
  substantiallyAllEligible : Bool := true
  disabledAtSeparation : Bool := false
  firstFailure : Option Date := none
  noticeMailed : Option Date := none
  courtDeadline : Option Date := none
  treasuryExtension : Option Date := none
  corrected : Option Date := none
  ministryEarnedIncome : Nat := 0
  ministryServiceMonths : Nat := 0
  usedByChurch : Nat := 0
  deriving Repr, FromJson, ToJson

def requiredChurchAggregation (x : EmployerRelationships) :=
  x.nonqualifiedChurchAndListedCounterpart && x.controlledDirectorsBP ≥ 8000

def aggregateChurch414 (x : EmployerRelationships) (base : Bool) :=
  requiredChurchAggregation x || (if !x.bothChurchEligible then base
    else x.jointElection || (base && !x.separateElectionChurchAndOther && x.fundingBP ≥ 8000 &&
      x.operationalManagement))

def churchDeadline (x : EmployerRelationships) : Option Date :=
  let dates := [x.noticeMailed.map (Statute.plusDays 270),x.courtDeadline,x.treasuryExtension].filterMap id
  dates.foldl (fun acc d => if acc.any (fun t => t.stamp > d.stamp) then acc else some d) none

def timelyChurchCorrection (x : EmployerRelationships) :=
  x.firstFailure.isSome && x.corrected.any (fun d => d.valid &&
    x.firstFailure.any (fun first => first.valid && first.stamp ≤ d.stamp) &&
    (churchDeadline x).any (fun last => last.valid && d.stamp ≤ last.stamp))

def sponsorControlRows (x : EmployerRelationships) : List Finding :=
  let rule := instructionIf true
  let timely := timelyChurchCorrection x
  let church := x.churchSponsorOrPrincipalBenefitsEntity && (timely ||
    (!x.primarilyUnrelatedBusiness && x.substantiallyAllEligible && x.firstFailure.isNone))
  [rule "Count predecessor service for pension purposes.",
   countIf x.maintainsPredecessorPlan x.predecessorMonths,
   countIf (!x.maintainsPredecessorPlan) (min x.allowedByRegulation x.predecessorMonths),
   instructionIf x.corporate1563 "Combine employees for sections 401, 408(k) and (p), 410, 411, 415 and 416. Disregard 1563(a)(4) and (e)(3)(C). Allocate joint 404(a) limits by regulation.",
   rule "Modify attribution under section 1563.",
   rule "Disregard community property.",
   rule "Do not recreate excluded spousal attribution indirectly through option and family rules unless prescribed.",
   rule "Child attribution alone from parents whose shares are not mutually attributed does not create control unless prescribed.",
   rule "Use section 410(b)(6)(C) transaction rules when this attribution changes group status.",
   instructionIf (aggregateChurch414 x x.commonControl) "Combine employees in commonly controlled incorporated or unincorporated businesses.",
   instructionIf x.bothChurchEligible "Limit ordinary church aggregation under common control and affiliated service rules.",
   ratioIf x.bothChurchEligible x.fundingBP 10000,
   instructionIf x.operationalManagement "Require involvement of the funding organization in daily operations.",
   instructionIf (requiredChurchAggregation x) "Combine nonqualified church-controlled organizations and their specified counterparts at eighty percent representative or controlled directors.",
   instructionIf x.jointElection "Permit a continuing joint election by the associated church or designee until revocation on notice.",
   instructionIf x.separateElectionChurchAndOther "Permit continuing separation of churches from other entities until revocation on notice.",
   instructionIf (RetirementLaw.government x.sponsor) "Include qualifying public, railroad, international and essential noncommercial tribal government plans.",
   instructionIf church "Recognize an exempt church's plan for employees and beneficiaries.",
   instructionIf (!church) "Exclude nonconforming plans.",
   instructionIf x.primarilyUnrelatedBusiness "Disqualify primary unrelated business coverage.",
   instructionIf (!x.substantiallyAllEligible) "Require substantially all participants to be eligible workers or beneficiaries.",
   rule "Apply the church definitions.",
   rule "Include church-controlled or associated organizations principally administering or financing employee benefits.",
   rule "Identify church employees.",
   rule "Include practicing ordained, commissioned or licensed ministers regardless of payor.",
   rule "Include employees of exempt controlled or associated entities.",
   rule "Include eligible separated workers.",
   rule "Treat the church as employer of deemed employees.",
   rule "Use common religious bonds and convictions to determine association.",
   rule "Preserve status despite limited post-separation arrangements.",
   rule "Retain accrued benefits or account for payment under the plan.",
   countIf (!x.disabledAtSeparation) 60 ++ instructionIf x.disabledAtSeparation "Permit continued contributions beyond five years for disability under the plan or section 72(m)(7).",
   instructionIf timely "Cure the correction year and all prior years retroactively.",
   optionalDate (if timely then none else x.firstFailure),
   rule "Determine the correction period.",
   optionalDate (x.noticeMailed.map (Statute.plusDays 270)),
   optionalDate x.courtDeadline,
   optionalDate x.treasuryExtension,
   optionalDate (churchDeadline x),
   rule "Apply minister participation rules.",
   rule "Recognize practicing ordained, commissioned or licensed ministers.",
   rule "Include self-employed ministry.",
   rule "Include ministry outside a religiously affiliated 501(c)(3) employer.",
   rule "Deem a self-employed minister's employer an exempt 501(c)(3) under 403(b) and 404(a)(10).",
   rule "For the self-employed minister use the following amounts.",
   amountIf true x.ministryEarnedIncome,
   ratioIf true x.ministryServiceMonths 12,
   rule "Permit an otherwise nonparticipating employer to omit a practicing minister participating in a church plan from specified coverage and discrimination tests.",
   amountIf true (x.ministryEarnedIncome-x.usedByChurch) ++ instructionIf true "Do not reuse church-plan pay in nonchurch plans.",
   rule "Apply church-employee exclusion to church plan contributions for a qualified outside minister."]

structure PlanAdministration where
  requiredEmployers : Nat := 1
  negotiatedAndLaborConditions : Bool := false
  terminatedAsMulti : Bool := false
  valid1980OptOut : Bool := false
  valid2006OptIn : Bool := false
  nonexemptMajorityInPriorYear : Bool := false
  administratorNamed : Bool := false
  jointLaborManagement : Bool := false
  employeeDesignated : Nat := 0
  eligiblePublicPickup : Nat := 0
  solelyIndividualAccounts : Bool := false
  partlyBasedOnAccounts : Bool := false
  deriving Repr, FromJson, ToJson

def multiemployer414 (x : PlanAdministration) :=
  if x.valid2006OptIn then !x.nonexemptMajorityInPriorYear
  else !x.valid1980OptOut && (x.terminatedAsMulti ||
    (x.requiredEmployers > 1 && x.negotiatedAndLaborConditions))

def administratorRows (x : PlanAdministration) : List Finding :=
  let rule := instructionIf true
  let hybrid := !x.solelyIndividualAccounts && x.partlyBasedOnAccounts
  [instructionIf (multiemployer414 x) "Treat as a multiemployer plan.",
   countIf true x.requiredEmployers,
   rule "Require collective bargaining between employers and employee organizations.",
   rule "Apply Labor Department additional requirements.",
   rule "Combine businesses under common control.",
   instructionIf x.terminatedAsMulti "Carry preceding year status after title IV termination.",
   rule "Use prior law for years beginning before the 1980 amendments.",
   instructionIf x.valid1980OptOut "Respect authorized irrevocable PBGC opt-out within one year of the 1980 Act.",
   rule "Require pre-enactment failure of the stated contribution condition.",
   rule "Require consistent earlier PBGC, Labor and tax filings.",
   rule "Limit the special election window to one year after the 2006 Act.",
   rule "Permit revocation of the earlier opt-out through PBGC procedures.",
   rule "Allow qualifying or specially designated plans to elect multiemployer status.",
   rule "Test each of the three preceding years.",
   rule "Require substantially all contributions by section 501 exempt organizations.",
   rule "Require establishment before September 2, 1974.",
   rule "Apply the designated plan year beginning in 1999 or later and ending before 2008.",
   instructionIf (x.valid2006OptIn && x.nonexemptMajorityInPriorYear) "End special elected status in the year following majority nonexempt contributions.",
   rule "Infer no prior classification merely from making the election.",
   rule "Include the section 501(c)(5) Chicago sponsor established August 12, 1881.",
   rule "Accept agreements permitting signatory contributions or participation.",
   rule "Identify the administrator.",
   instructionIf x.administratorNamed "Use the plan's express designee.",
   rule "Apply statutory defaults absent designation.",
   instructionIf (!x.administratorNamed && x.requiredEmployers == 1 && !x.jointLaborManagement) "Use the single employer.",
   instructionIf (!x.administratorNamed && (x.requiredEmployers > 1 || x.jointLaborManagement)) "Use the representative board or association.",
   rule "Use the regulatory designee otherwise.",
   amountIf true (x.employeeDesignated-x.eligiblePublicPickup),
   rule "Apply employee designations to section 401(a) trust contributions.",
   rule "Apply employee designations to section 403(a) plans.",
   amountIf true (min x.employeeDesignated x.eligiblePublicPickup) ++ instructionIf true "Treat specified state, local and tribal governmental pickups as employer funds.",
   instructionIf x.solelyIndividualAccounts "Defined contribution benefits use solely individual account amounts including experience and forfeitures.",
   instructionIf (!x.solelyIndividualAccounts) "Otherwise classify as defined benefit.",
   instructionIf hybrid "Special rules for separate-account portions of employer-funded defined benefit plans.",
   instructionIf hybrid "Use defined contribution treatment for section 410.",
   instructionIf hybrid "Split the account and remainder under 72(d), 411(a)(7)(A), 415 and 401(m).",
   instructionIf hybrid "Use defined benefit treatment for section 4975."]

def linkedCharities (fund : Nat) : EmployerRelationships :=
  {bothChurchEligible := true, fundingBP := fund, operationalManagement := true, commonControl := true}

theorem church_aggregation_requires_operating_control_or_override :
    aggregateChurch414 (linkedCharities 7999) true = false ∧
    aggregateChurch414 (linkedCharities 8000) true = true ∧
    aggregateChurch414 {linkedCharities 8000 with operationalManagement := false} true = false ∧
    aggregateChurch414 {linkedCharities 1 with jointElection := true} false = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
