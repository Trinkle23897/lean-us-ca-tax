import TaxLaw.PensionSponsorsAndSharedControl

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure PensionSplitPart where
  targetAndNormalCost430 : Nat
  minimumBeforeExtra : Nat
  allocated : Nat
  excludedFromApportionment : Bool
  deriving Repr, ToJson, FromJson

def pensionGap (p : PensionSplitPart) :=
  if p.excludedFromApportionment then 0 else p.targetAndNormalCost430-p.minimumBeforeExtra

structure PensionDivision where
  beforeAfterBenefits : List (Nat × Nat)
  fairValueBefore : Nat
  part : PensionSplitPart
  remaining : List PensionSplitPart
  titleIVMulti : Bool
  bridgeBank : Bool
  deriving Repr, ToJson, FromJson

def assetsBeforeDivision (x : PensionDivision) :=
  ((x.part :: x.remaining).map (fun p =>
    if p.excludedFromApportionment then p.allocated else p.minimumBeforeExtra)).sum
def relativeGap (x : PensionDivision) := ((x.part :: x.remaining).map pensionGap).sum

def equitableDivision (x : PensionDivision) : Option Bool := do
  if x.titleIVMulti then return true
  let gap := relativeGap x
  let excess := x.fairValueBefore-assetsBeforeDivision x
  guard (excess == 0 || gap > 0)
  let parts := x.part :: x.remaining
  return (parts.map (·.allocated)).sum == x.fairValueBefore &&
    x.beforeAfterBenefits.all (fun j => j.2 ≥ j.1) &&
    parts.all (fun p => p.allocated ≥ p.minimumBeforeExtra && (p.excludedFromApportionment ||
      (p.allocated-p.minimumBeforeExtra)*gap == pensionGap p*excess))

def pensionDivisionRows (x : PensionDivision) : List Finding :=
  let rule := instructionIf true
  let loss := !x.titleIVMulti && x.beforeAfterBenefits.any (fun p => p.2 < p.1)
  let included := !x.titleIVMulti && !x.part.excludedFromApportionment
  let gap := pensionGap x.part
  let total := relativeGap x
  let calculate := included && total > 0
  let required := assetsBeforeDivision x
  let extra := x.fairValueBefore-required
  [instructionIf loss "Deny section 401 and 403(a) qualification on post-September 2, 1974 mergers, consolidations or transfers lowering a participant's hypothetical termination benefit outside title IV multiemployer exception.",
   rule "Apply asset rules on defined benefit division.",
   rule "Include the original plan.",
   rule "Include each spun-off plan.",
   shareIf calculate (gap*extra) total ++ instructionIf (equitableDivision x == some false) "Reject allocation inconsistent with participant protections or required asset division." ++ reviewIf (included && total == 0 && extra > 0) "Determine allocation with no positive funding gap.",
   ratioIf calculate gap total,
   amountIf calculate gap,
   amountIf calculate x.part.targetAndNormalCost430,
   amountIf calculate x.part.minimumBeforeExtra,
   amountIf calculate total,
   amountIf included extra,
   amountIf included x.fairValueBefore,
   amountIf included required,
   rule "Omit the following plans but add assets actually allocated to them to mandatory allocations.",
   rule "Omit sponsors outside the original controlled group.",
   rule "Omit plans without the specified continuing common employer maintenance.",
   rule "Omit terminated plans.",
   rule "Use 414(b), (c), (m), (o) controlled groups.",
   instructionIf x.titleIVMulti "Exempt title IV multiemployer coverage before or after division.",
   rule "Apply similar rules to equivalent transactions unless excepted.",
   rule "Apply special bridge depository rules.",
   rule "Aggregate the bridge with the group of a qualifying insured bank.",
   rule "Require a defined benefit plan.",
   rule "Require a regulatory closure.",
   rule "Require bridge receipt of assets and liabilities.",
   rule "Condition compliance on bridge rights.",
   shareIf x.bridgeBank extra 2 ++ instructionIf x.bridgeBank "Permit a claim on behalf of transferred workers, former employees and beneficiaries up to half of excess assets.",
   rule "Require the bridge's prior written consent for other transactions affecting those assets."]

def dividingPlanAssets (allocated : Nat) : PensionDivision :=
  ⟨[(15000,16000)],150000,⟨85000,60000,allocated,false⟩,
   [⟨80000,30000,135000-allocated,false⟩,⟨0,8000,15000,true⟩],false,false⟩

theorem split_uses_relative_gap_after_excluded_assets :
    equitableDivision (dividingPlanAssets 75000) = some true ∧
    equitableDivision (dividingPlanAssets 75001) = some false := by decide +kernel

structure BenefitWorkforce where
  serviceOrganizationOwnerRegularPartner : Bool
  historicEmployeeServiceSupplier : Bool
  hceOwnershipBP : Nat
  principalRegularManagement : Bool
  outsideWorkerByAgreement : Bool
  serviceMonths : Nat
  primaryControl : Bool
  leasingBenefitForRecipient : Nat
  leasedCount : Nat
  nonHighlyPaidWorkforce : Nat
  coveredUnderNonintegratedMoneyPurchase : Bool
  minimumRateBP : Nat
  immediateVestingAndRequiredParticipation : Bool
  deriving Repr, FromJson, ToJson

def affiliatedEmployer414 (p : EmployerRelationships) (x : BenefitWorkforce) :=
  aggregateChurch414 p (x.principalRegularManagement || x.serviceOrganizationOwnerRegularPartner ||
    (x.historicEmployeeServiceSupplier && x.hceOwnershipBP ≥ 1000))

def countsLeasedWorker (x : BenefitWorkforce) :=
  x.outsideWorkerByAgreement && x.serviceMonths ≥ 12 && x.primaryControl

def leasingException (x : BenefitWorkforce) :=
  countsLeasedWorker x && x.leasedCount > 0 && 5*x.leasedCount ≤ x.nonHighlyPaidWorkforce &&
    x.coveredUnderNonintegratedMoneyPurchase && x.minimumRateBP ≥ 1000 &&
    x.immediateVestingAndRequiredParticipation

def serviceEmployerRows (p : EmployerRelationships) (x : BenefitWorkforce) : List Finding :=
  let rule := instructionIf true
  let affiliated := affiliatedEmployer414 p x
  let leased := countsLeasedWorker x
  let safe := leasingException x
  [instructionIf affiliated "Treat all affiliated service employees as one employer for the listed tests.",
   rule "Start with a service organization.",
   rule "Include participating service organizations as follows.",
   rule "Require an ownership or partnership interest in the first organization.",
   rule "Require regular performance for or association in serving others with the first organization.",
   rule "Also include other employee-service suppliers on these conditions.",
   rule "Require significant business providing services historically performed by employees.",
   ratioIf x.historicEmployeeServiceSupplier x.hceOwnershipBP 10000 ++ instructionIf x.historicEmployeeServiceSupplier "Require at least ten percent ownership by HCEs of the first or associated service organizations.",
   rule "Define service by the organization's principal business.",
   rule "Use these benefits tests.",
   rule "Apply 401(a)(3), (4), (7), (16), (17) and (26).",
   rule "Apply 408(k), 408(p), 410, 411, 415 and 416.",
   rule "Include the management group.",
   instructionIf x.principalRegularManagement "Include a principal regular management business serving one organization or its related group.",
   rule "Include the served organization and related organizations.",
   rule "Use section 144(a)(3) relationships.",
   rule "Apply organizational definitions.",
   rule "Include corporations, partnerships and other organizations.",
   rule "Use 318(a) ownership without community property.",
   rule "Modify stock attribution.",
   rule "Disregard community property.",
   rule "Preserve spousal attribution exclusions against indirect attribution from a child under 21 unless otherwise prescribed.",
   rule "Common attribution to a child under 21 alone does not affiliate the parents' separate organizations absent spousal attribution unless otherwise prescribed.",
   rule "Treat status changes from attribution as section 410(b)(6)(C) transactions.",
   instructionIf leased "Apply leased employee benefit tests.",
   instructionIf (leased && !safe) "Count leased employees as employees of the recipient for pension tests.",
   amountIf leased x.leasingBenefitForRecipient,
   instructionIf leased "Exclude common-law employees from the leasing definition.",
   rule "Require a service agreement with the supplier.",
   rule "Require at least a year of substantially full-time service to the recipient or related persons.",
   rule "Require primary direction or control by the recipient.",
   rule "Apply listed qualification and benefit requirements.",
   rule "Apply specified section 401(a) requirements.",
   rule "Apply 408(k), 408(p), 410, 411, 415 and 416.",
   instructionIf leased "Apply 79, 106, 117(d), 125, 127, 129, 132, 137, 274(j), 505 and 4980B even under the pension safe harbor.",
   rule "Apply after the first full service year.",
   countIf leased x.serviceMonths ++ instructionIf leased "Credit earlier service otherwise meeting the test.",
   instructionIf safe "Except this worker for pension tests only.",
   rule "Require coverage by the leasing employer's qualifying plan.",
   ratioIf leased x.leasedCount x.nonHighlyPaidWorkforce,
   rule "Require all plan conditions.",
   rule "Require money purchase and nonintegrated employer rate at least ten percent.",
   rule "Require immediate full vesting.",
   rule "Immediate participation except workers serving substantially only the supplier.",
   rule "Disregard a worker paid under $1,000 in each of the four consecutive plan years for immediate entry.",
   rule "Define the workforce.",
   rule "Use section 414(q) HCE status.",
   countIf leased x.nonHighlyPaidWorkforce,
   rule "Include regular non-HCE employees with one substantially full-time year.",
   rule "Include leased non-HCEs before this exception.",
   rule "Use section 415 compensation with these inclusions.",
   rule "Include section 402(e)(3) and (h)(1)(B) deferrals.",
   rule "Include section 125 cafeteria reductions.",
   rule "Include 403(b) salary reductions.",
   rule "Apply related-person and group rules.",
   rule "Use section 144(a)(3).",
   rule "Aggregate under 414(b), (c), (m), (o).",
   rule "Require regulations preventing benefit and 457 avoidance.",
   rule "Cover separate organizations.",
   rule "Cover leasing.",
   rule "Cover other arrangements.",
   rule "Minimize records for employers without top-heavy plans using insignificant outside labor."]

def contractedOffice (workers : Nat) : BenefitWorkforce :=
  ⟨false,true,1000,false,true,15,true,6000,workers,30,true,1000,true⟩

theorem leased_plan_relief_ends_above_one_fifth :
    leasingException (contractedOffice 6) = true ∧ leasingException (contractedOffice 7) = false ∧
    countsLeasedWorker (contractedOffice 6) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
