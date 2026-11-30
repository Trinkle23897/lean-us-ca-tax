import TaxLaw.HomeClaimWindows
import TaxLaw.VeteranTimeliness

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ParcelClaims
open California (Date)

inductive VeteranFiler where
  | self | spouse | guardian | conservator | power | estateRepresentative | trustFiduciary | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure BenefitProof where
  byWhom : VeteranFiler
  firstClaim : Bool
  affidavitComplete : Bool
  personallySwornOr253 : Bool
  mailedUnderPerjury : Bool
  financialKnowledgeDeclared : Bool
  requiredAddedProof : Bool
  requiredDetailsIncludingIdentifier : Bool
  ownedAndOccupiedOrNextLienIntent : Bool
  disabilityProof : Bool
  deceasedClaimant : Bool
  deriving Repr, ToJson, FromJson
namespace BenefitProof
def represents (c : BenefitProof) := [VeteranFiler.guardian,.conservator,.power].contains c.byWhom
def ordinary (c : BenefitProof) :=
  ([VeteranFiler.self,.spouse].contains c.byWhom || (c.represents && c.financialKnowledgeDeclared)) &&
    c.affidavitComplete && c.requiredAddedProof &&
    (c.personallySwornOr253 || (!c.firstClaim && c.mailedUnderPerjury))
def rows (c : BenefitProof) : List EstimateLine :=
  [metTest c.ordinary ++ taxLine (!c.firstClaim) "May mail under penalty of perjury.",
   taxLine c.represents "Declare sufficient knowledge of claimant's financial affairs under penalty of perjury."]
def disabledRows (c : BenefitProof) : List EstimateLine :=
  let estate := c.deceasedClaimant && c.byWhom == .estateRepresentative
  let trust := c.deceasedClaimant && c.byWhom == .trustFiduciary
  [metTest (c.requiredDetailsIncludingIdentifier && c.ownedAndOccupiedOrNextLienIntent && c.disabilityProof &&
     (c.byWhom == .self || estate || trust)),
   taxLine estate "Estate representative may file.",taxLine trust "Trustee may file."]
end BenefitProof

structure DisabledInstallment where
  claim : VeteranClaim
  secondChosen : Bool
  firstPaidByDecemberTen : Bool
  secondPaidByDecemberTen : Bool
  taxReductionCents : Nat
  secondDueCents : Nat
  claimedToAuditor : Bool
  deriving Repr, ToJson, FromJson
def disabledPercent (c : VeteranClaim) :=
  ((cancellation c).toOption.map (·.rateOnRemainder)).getD 0
def DisabledInstallment.rows (c : DisabledInstallment) : List EstimateLine :=
  let benefit := (cancellation c.claim).toOption
  let pct := (benefit.map (·.rateOnRemainder)).getD 0
  let amount := (benefit.map (·.totalTimes100Cents)).getD 0
  let late := pct == 90 || pct == 85
  let second := late && c.claim.filed.stamp>20251115
  let paid := c.firstPaidByDecemberTen && c.secondPaidByDecemberTen
  let refund := refundRequired (second && c.secondChosen) paid c.claimedToAuditor
    c.taxReductionCents c.secondDueCents
  [fractionLine late amount 10000 ++
     missingEstimate (pct==0) "Confirm eligibility, 2025 filing clock and refund or cancellation period.",
   rateAtRow (pct==90) 90 100,rateAtRow (pct==85) 85 100,
   fractionLine (late && c.claim.alreadyTimelyBasicCents>0)
     ((benefit.map (·.furtherTimes100Cents)).getD 0) 10000,
   taxLine second "Partial relief may apply to the second installment." ++
     taxLine (second && c.secondChosen && !c.firstPaidByDecemberTen) "Delinquent first installment with penalty." ++
     taxLine refund "Auditor must refund.",
   metTest paid,metTest (c.taxReductionCents>c.secondDueCents)]

def ratingEvent (c : VeteranClaim) (delayed : Bool) : Option (Date × Date) :=
  match c.reason with
  | .newEligibility since receipt =>
    if receipt.isSome == delayed && (delayed || since.stamp > 20250101)
    then some (since,receipt.getD since) else none
  | _ => none
def newDisabledRows (c : VeteranClaim) (delayed : Bool) : List EstimateLine :=
  let event := ratingEvent c delayed
  let (effective,received) := event.getD (c.filed,c.filed)
  let pct := disabledPercent c
  let available := event.isSome && pct>0
  [quarterDate available (initialDeadline received) ++
     installmentLine (available && pct==100) c.fullEligibleCents ++
     missingEstimate (event.isSome && pct==0) "Confirm entitlement, proration, eligible dates and refund period.",
   quarterDate available effective ++
     taxLine (available && !delayed) "Prorate all lien assessments, including supplemental and escape."]
def delayedRatingRows (c : VeteranClaim) := newDisabledRows c true
def newEligibilityRows (c : VeteranClaim) := newDisabledRows c false

def representativeAffidavit : BenefitProof := ⟨.guardian,true,true,true,false,true,true,true,true,true,false⟩
def ordinaryWinterClaim : LateOwnerClaim :=
  {lateOnRoll 10 with dates := {winterFiling 10 with homeowner:=false},taxReductionCents:=3200}
def disabledAnnual (day : Nat) : DisabledInstallment := ⟨upgradeClaim day,true,true,true,77000,90000,true⟩
def newDisabled : VeteranClaim := ⟨.newEligibility ⟨2025,4,30⟩ none,⟨2026,1,1⟩,true,true,140000,0⟩
set_option maxRecDepth 12000 in
theorem delayed_rating_clock_later :
    disabledPercent (delayedClaim 3) = 100 ∧ disabledPercent (delayedClaim 4) = 85 ∧
    disabledPercent newDisabled=100 := by decide
theorem december_disabled_late_tier :
    disabledPercent (disabledAnnual 10).claim=90 ∧ disabledPercent (disabledAnnual 11).claim=85 := by decide

end TaxLaw.IncomeDeductionsLaw
