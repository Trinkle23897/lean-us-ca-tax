import TaxLaw.QualificationThroughCoverage
import TaxLaw.OpeningRothAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California Retirement

inductive SourceForRoth
  | rothIRA | iraConversion | planRoll | designatedRoth | survivor
  deriving Repr, ToJson, FromJson, BEq

structure RothTaxYear where
  designated : Bool
  /-- Exclude the separately specified tuition transfer from ordinary Roth deposits. -/
  deposits : Retirement.Deposit
  tuition : Option Pension.School := none
  source : SourceForRoth := .rothIRA
  meetsSourceRequirements : Bool := false
  fromRestrictedSimpleRoth : Bool := false
  toSimple : Bool := false
  incoming : Nat := 0
  taxableOnConversion : Nat := 0
  survivorGratuity : Nat := 0
  usedForCoverdell : Nat := 0
  movedContribution : Nat := 0
  movedOn : Option Date := none
  returnDeadlineWithExtensions : Date := ⟨2026,4,15⟩
  trusteeTransfer : Bool := false
  includesAllocableNetIncome : Bool := false
  allowedDeductionOnMovedAmount : Bool := false
  attemptedConversionReversal : Bool := false
  owner : RothOwner
  deriving Repr, ToJson, FromJson

def tuitionIntoRoth (x : RothTaxYear) :=
  let d := x.deposits
  let room := (capPair d).commonLimit - d.traditional - d.roth
  match x.tuition with
  | none => 0
  | some q => if x.designated && q.paid.valid2025 then Pension.cap q room else 0

def rothContributionMaximum (x : RothTaxYear) :=
  let c := capPair x.deposits
  if x.designated then min (c.commonLimit - x.deposits.traditional)
    (c.rothLimit + tuitionIntoRoth x) else 0

def rolloverToRoth (x : RothTaxYear) :=
  if !x.designated || !x.meetsSourceRequirements || (x.fromRestrictedSimpleRoth && !x.toSimple) then 0
  else if x.source == .survivor then min x.incoming (x.survivorGratuity-x.usedForCoverdell)
  else x.incoming

def recharacterized (x : RothTaxYear) :=
  x.trusteeTransfer && x.includesAllocableNetIncome && !x.allowedDeductionOnMovedAmount &&
    !x.attemptedConversionReversal && x.returnDeadlineWithExtensions.valid &&
    x.movedOn.any (fun d => d.valid && d.stamp ≤ x.returnDeadlineWithExtensions.stamp)

def rothDrawPenaltyBase (ca : Bool) (x : RothTaxYear) :=
  let out := allocate x.owner
  if x.owner.primary.specialPurposeIRA then 0
  else if ca then out.californiaPenaltyBase else out.federalPenaltyBase

def validRothDistribution (x : RothTaxYear) :=
  let f := x.owner.primary
  x.designated && RetirementLaw.datesRoth false f && !f.correctedExcess &&
  (!f.specialPurposeIRA || x.owner.amount ≤ 10000) &&
  sequenceOK (f.firstContributionTaxYear-1) x.owner.conversionBalances

def rothContributionRows (x : RothTaxYear) : List Finding :=
  let rule := instructionIf x.designated
  let d := x.deposits
  let caps := capPair d
  let (floor,width) := threshold d.filing d.separateApartAllYear
  let excess := d.magiRoth.toNat-floor
  let preliminary := reduced caps.commonLimit width excess
  let reduction := caps.commonLimit-preliminary
  let school := tuitionIntoRoth x
  let maximum := rothContributionMaximum x
  [instructionIf true "Apply ordinary IRA law except as varied for Roth accounts.",
   instructionIf x.designated "Require prescribed designation at establishment.",
   amountIf x.designated 0 ++ instructionIf x.designated "Deny a section 219 deduction for Roth deposits.",
   amountIf true maximum,
   amountIf true caps.commonLimit,
   amountIf true d.traditional,
   amountIf true preliminary,
   amountIf true excess,
   balanceIf true d.magiRoth,
   amountIf true floor,
   amountIf true width,
   instructionIf true "Round the reduced limit upward in tens and preserve the minimum positive $200 rule.",
   instructionIf true "Use modified AGI and filing status.",
   balanceIf true d.magiRoth ++ instructionIf true "Exclude section 408A(d)(3) inclusions from section 219(g)(3) adjusted income.",
   amountIf true floor,
   amountIf (floor == 236000) floor ++ instructionIf (floor == 236000) "Index the joint $150,000 limit.",
   amountIf (floor == 150000) floor ++ instructionIf (floor == 150000) "Index the $95,000 limit for other eligible filers.",
   amountIf (floor == 0) floor,
   instructionIf d.separateApartAllYear "Apply 219(g)(4) to separate filers apart throughout the year.",
   rule "Index joint and unmarried amounts after 2006.",
   rule "Multiply the base by the inflation adjustment.",
   rule "Use section 1(f)(3) with 2005 base.",
   rule "Round the increment to the nearest thousand dollars.",
   amountIf true (min school reduction),
   amountIf true school,
   amountIf true reduction,
   rule "Exempt Roth IRAs from specified lifetime distribution rules.",
   rule "Displace section 401(a)(9)(A) minimum distributions before death.",
   rule "Waive the incidental death benefit requirement.",
   amountIf true (rolloverToRoth x),
   rule "Omit qualified transfers from ordinary IRA contribution limits.",
   amountIf true school ++ instructionIf true "Count qualified tuition program transfers against annual room.",
   rule "Attribute timely prior-year contributions under section 219(f)(3)."]

def rothDistributionRows (x : RothTaxYear) : List Finding :=
  let rule := instructionIf true
  let q := x.owner
  let a := allocate q
  let f := q.primary
  let valid := validRothDistribution x
  let qualified := valid && a.qualified
  let recent := (layers false (q.amount-q.regularContributionsRemaining) q.conversionBalances).withinWindowPreviouslyTaxed
  let incoming := rolloverToRoth x
  let military := x.source == .survivor
  let converting := incoming > 0 && (x.source == .iraConversion || x.source == .planRoll)
  let taxable := min incoming x.taxableOnConversion
  [rule "Apply Roth-specific distribution characterization.",
   amountIf qualified 0,
   rule "Determine qualification per distribution.",
   instructionIf qualified "Treat this payment as a qualified Roth withdrawal.",
   dateIf true (ISO.afterMonths f.born 714),
   instructionIf f.disabledOrAfterDeath "A beneficiary or estate may qualify on or after owner death.",
   instructionIf f.disabledOrAfterDeath "Alternatively recognize disability proved under section 72(m)(7).",
   instructionIf f.specialPurposeIRA "Include qualified first-time buyer dollars.",
   countIf true (rothStart f+5),
   instructionIf f.correctedExcess "Exclude the returned contribution and net income under 408(d)(4) from qualified distributions.",
   instructionIf converting "Use conversion inclusion rules in place of exclusion for plan rollovers.",
   amountIf converting taxable,
   amountIf converting 0 ++ instructionIf converting "Waive section 72(t) on conversion.",
   rule "For 2010 conversions split over 2011 and 2012 unless electing current inclusion.",
   rule "Freeze the election at the applicable due date.",
   amountIf converting incoming,
   instructionIf (converting && x.source == .iraConversion) "Count conversion of another IRA as a distribution.",
   rule "Require prescribed additional reporting by trustees and section 6047(d)(1) payors.",
   rule "Apply the following transition rules only to amounts split under the 2010 rule.",
   rule "Accelerate taxable conversion portions distributed in 2010 and 2011 into those years.",
   rule "Limit inclusion to original deferred income less prior inclusions.",
   rule "Accelerate the remainder into the year of death.",
   rule "Allow spousal succession on election by the deadline for the death year if acquiring the whole interest.",
   instructionIf (recent > 0) "Test early distributions allocated to recent rollovers.",
   amountIf valid a.fromConversions,
   amountIf valid recent,
   amountIf valid (rothDrawPenaltyBase false x),
   instructionIf valid "Charge recapture only against the previously taxable converted amount within its own five-tax-year window.",
   rule "Aggregate Roth holdings separately from other IRAs.",
   amountIf valid a.taxableEarnings ++ reviewIf (!valid) "Supply ordered conversion layers, dates and a separately qualified distribution portion.",
   amountIf valid (a.fromContributions+a.fromConversions),
   instructionIf valid "Order distributions after aggregating outstanding contributions and prior payments.",
   amountIf valid a.fromContributions,
   amountIf valid a.fromConversions,
   amountIf valid recent ++ instructionIf valid "In each FIFO rollover layer, use previously taxable principal first.",
   instructionIf f.specialPurposeIRA "Apply the section 72(t)(2)(F) first-home exception.",
   amountIf (recharacterized x) x.movedContribution,
   instructionIf x.includesAllocableNetIncome "Move accompanying net income with the trustee transfer.",
   instructionIf (!x.allowedDeductionOnMovedAmount) "Limit to the nondeducted portion.",
   instructionIf x.attemptedConversionReversal "Deny recharacterization of a section 408A(d)(3) rollover or conversion.",
   dateIf x.movedOn.isSome x.returnDeadlineWithExtensions,
   rule "Classify qualified transfers.",
   amountIf true incoming,
   amountIf (x.source == .rothIRA) incoming,
   instructionIf converting "Require eligible source plan and qualified rollover.",
   instructionIf (x.source == .iraConversion) "Apply section 408(d)(3).",
   instructionIf (x.source == .planRoll || x.source == .designatedRoth) "Apply section 402(c), 403(b)(8), or 457(e)(16).",
   amountIf true (tuitionIntoRoth x) ++ instructionIf true "Preserve contributed and earned tuition amounts. Ignore IRA conversions for the once-a-year rule.",
   amountIf military incoming ++ instructionIf military "Permit specified survivor pay contributed before the first anniversary of receipt.",
   amountIf military x.survivorGratuity,
   amountIf military x.usedForCoverdell,
   instructionIf military "Waive annual rollover frequency.",
   amountIf military incoming ++ instructionIf military "Count the qualifying survivor payment as investment in a nonqualified draw.",
   instructionIf (x.fromRestrictedSimpleRoth && !x.toSimple) "Deny early Roth SIMPLE rollovers outside another SIMPLE account."]

def rothAccountRows (x : RothTaxYear) :=
  whenPlanApplies x.designated (rothContributionRows x ++ rothDistributionRows x)

def incomeAboveRothLimit (used529 : Nat) : RothTaxYear :=
  {designated := true, deposits := {rothExample 169000 with traditional := 1500, roth := 0},
   owner := form5329 2000,
   tuition := some ⟨⟨2010,1,2⟩,⟨2025,2,5⟩,true,7700,used529,7000,1400⟩}

theorem school_transfers_keep_both_contribution_limits :
    rothContributionMaximum (incomeAboveRothLimit 0) = 5500 ∧
    rothContributionMaximum (incomeAboveRothLimit 31000) = 4000 ∧
    rothContributionMaximum (incomeAboveRothLimit 35000) = 0 := by decide +kernel

theorem distinct_prior_tax_produces_different_recapture :
    rothDrawPenaltyBase false (incomeAboveRothLimit 0) = 22000 ∧
    rothDrawPenaltyBase true (incomeAboveRothLimit 0) = 20000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
