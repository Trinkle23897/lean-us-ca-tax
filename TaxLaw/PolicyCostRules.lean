import TaxLaw.AcquisitionPremiumClasses

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers (Sales Acquisition Amortized acquisitionRate)

structure CostStatement where
  raw : Acquisition
  details : List AcquisitionDetails
  partTwoCompany : Bool := false
  qualifyingCedingCommissionAfter19900929 : Nat := 0
  regulatoryExceptionalDeferralFinding : Bool := false
  deriving Repr, ToJson, FromJson
def categoryBase (s : Acquisition) (rate : Nat) (gross : Bool) :=
  let lines := s.premiumClasses.filter (fun p => acquisitionRate p == rate)
  (lines.map (fun p => if gross then p.gross803 else p.returnAndReinsurance848)).sum
def customaryRates := [209,245,920]
def categoryWeight (s : Acquisition) (positive : Bool) :=
  (customaryRates.map (fun bp => bp*(categoryBase s bp positive-categoryBase s bp (!positive)))).sum
def acquisitionReport (x : CostStatement) :=
  (adjustedClasses x.raw x.details).bind fun a =>
    if x.regulatoryExceptionalDeferralFinding then none else (Insurers.purchaseCosts a).toOption

def costClassificationRows (x : CostStatement) (s : Acquisition) (ok : Bool) : List Finding :=
  let subset := fun (f : Sales → Bool) => countIf ok (s.premiumClasses.filter f).length
  let bar := fun (k : OtherPolicyExclusion) => countIf ok (x.details.filter (fun q => q.exclusion == k)).length
  [instructionIf ok "Classify the underlying contract.",
   subset (fun a => acquisitionRate a > 0),subset (fun a => acquisitionRate a == 0),
   subset (fun a => Insurers.pension818 a.pension),bar .flight,bar .qualifyingForeign,
   bar .medicalSavings,bar .healthSavings,
   subset (fun a => acquisitionRate a == 245),subset (·.employeesMembersOrSimilar),
   subset (·.groupPremiums),subset (·.beneficiariesOtherThanEmployerOrOrganization),
   subset (fun a => a.underlying == .combination),
   subset (fun a => a.underlying == .noncancelableOrGuaranteedRenewableAH),
   countIf ok (x.details.filter (·.reinsuranceOfUnderlying)).length ++
     instructionIf ok "Reinsurance follows the underlying policy classification.",
   subset (fun a => a.qualifiedLongTermCarePartOrRider && acquisitionRate a == 920)]

def costStatementRows (x : CostStatement) : List Finding :=
  let s := (adjustedClasses x.raw x.details).getD x.raw
  let result := acquisitionReport x
  let ok := result.isSome
  let expense := fun (f : Amortized → Nat) => centsIf ok ((result.map f).getD 0)
  let cap := (result.map (·.capitalizedCents)).getD 0
  let controlled := ok && s.otherMembersSpecifiedCents > 0
  let shares := fun (gross : Bool) => customaryRates.flatMap (fun r => amountIf ok (categoryBase s r gross))
  let pct := fun bp => ratioIf ok bp 10000 ++
    shareIf ok (bp*(categoryBase s bp true-categoryBase s bp false)) 10000
  let plus := categoryWeight s true
  let minus := categoryWeight s false
  let neg := ok && minus > 0
  let say := instructionIf ok
  [expense (·.totalDeductibleCents) ++ reviewIf (!ok) "Verify contract categories, deemed premiums, carry balances and special allocation rules.",
   expense (·.capitalizedCents),expense (·.new180MonthBaseCents) ++
     say "Begin monthly amortization with the first month in the second half of the year.",
   expense (·.new60MonthBaseCents),centsIf ok (Insurers.fastGroupCents (cap+s.otherMembersSpecifiedCents)),
   instructionIf controlled "Controlled-group calculation.",centsIf controlled (cap+s.otherMembersSpecifiedCents),
   expense (·.new60MonthBaseCents),
   instructionIf controlled "Apply §1563 without (a)(4), (b)(2)(D) or the exclusion of §842 carriers under (b)(2)(C).",
   centsIf ok s.ownReinsurancePortionOfSpecifiedCents,
   say "Limit capitalization to eligible general deductions.",expense (·.capitalizedCents),
   pct 209,pct 245,pct 920,centsIf ok s.generalDeductionsCents,
   say "Compute premiums by category.",
   customaryRates.flatMap (fun bp => amountIf ok (categoryBase s bp true-categoryBase s bp false)),
   shares true,shares false,say "Apply §803(b) to consideration and premium returns.",
   instructionIf (ok && x.partTwoCompany) "Apply accrual under §811(a) to the Part II insurer.",
   amountIf ok ((x.details.map (fun a => a.immediateSamePolicy808e+a.excludedSimilarDeemedPremiums)).sum),
   amountIf ok (x.details.map (·.cededOutsideUSAndSubpartF)).sum,
   say "Ceding and reinsuring companies report consistently under the regulations."] ++
  costClassificationRows x s ok ++
  [shareIf neg minus 10000,shareIf neg (min plus minus) 10000,
   shareIf neg (minus-plus) 10000,expense (fun a => a.balanceAfterNegativeCents.sum),
   expense (·.acceleratedReleaseCents),shareIf neg minus 10000,shares false,shares true,
   amountIf ok x.qualifyingCedingCommissionAfter19900929 ++
     say "Only §§848 and 197 may require capitalization of covered ceding commissions.",
   reviewIf x.regulatoryExceptionalDeferralFinding "Obtain the Secretary's separate rate for substantial excess deferral.",
   instructionIf x.regulatoryExceptionalDeferralFinding "Adjust the remaining category to avoid reducing any year's federal revenue."]

def policyCostExample : CostStatement :=
  {raw := life2025.beforeSpecialDeductions.acquisitionBeforeState,
   details := [{immediateSamePolicy808e := 10000},{},{}]}
def negativePolicyCosts : CostStatement :=
  {raw := Insurers.canceledPolicies true,details := [{},{}]}
theorem policy_negative_uses_newest_first :
    (acquisitionReport negativePolicyCosts).map (·.balanceAfterNegativeCents) = some [0,0,0] ∧
    (acquisitionReport negativePolicyCosts).map (·.unusedNegativeCents) = some 3895000 := by
  constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
