import TaxLaw.AlternativesToOrdinaryPublicDeferral

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts

def currentPublicAcceleration (q : PublicDeferralRecord) : Option Nat := do
  guard (q.participant.governmental != q.participant.exemptEligibleNonchurch &&
    q.paymentAndExceptionsVerifiedDisjoint && q.payment.day.valid2025)
  let inScope : Bool := match q.compensation with
    | .ineligibleUnderParagraphB | .schoolRetention .. => true
    | _ => false
  guard inScope
  let vested ← q.ineligibleDeferralFirstVested
  return if vested == 2025 then q.presentValueDeferredNetOfPriorInclusion-schoolProtected q else 0

def ineligiblePublicRows (q : PublicDeferralRecord) : List Finding :=
  let k := q.compensation
  let x := currentPublicAcceleration q
  let retained := match k with | .schoolRetention _ true _ => true | _ => false
  let paid := q.payment.amountPaidPretax+q.payment.otherwiseAvailablePretax
  let lea := match k with | .schoolRetention b _ _ => !b | _ => false
  let reward := match k with | .schoolRetention _ _ b => b | _ => false
  let filing := instructionIf retained
  let govt := q.participant.governmental
  let valid := govt && qualifiedPublicSaving q
  let excluded := fun (m : PublicCompensation) => instructionIf (m == k) "Exception to §457(f) inclusion."
  [instructionIf x.isSome "Apply ineligible-plan rules to residual.",
   optionalAmount x ++ countIf x.isSome (q.ineligibleDeferralFirstVested.getD 0),
   instructionIf x.isSome "Apply §72 to amounts made available including previously taxed basis.",
   instructionIf true "Test independent §457(f) exceptions.",
   excluded .protected401a,
   excluded .annuity403,
   excluded .property83,
   excluded .trust402b,
   excluded .excess415m,
   amountIf retained (schoolProtected q),
   instructionIf x.isSome "Use subsection (f) definitions.",
   instructionIf x.isSome "Includes individual contract.",
   instructionIf x.isSome "Future substantial service establishes forfeiture risk.",
   filing "Government or exempt education retention.",
   amountIf retained (schoolProtected q),
   instructionIf (retained && paid > 0) "Exception ends in year of payment or availability." ++ amountIf retained (min paid (schoolProtected q)),
   filing "Do not treat protected portion as deferred compensation.",
   filing "Eligible education sponsor.",
   instructionIf (retained && lea) "Local agency under 20 USC §7801.",
   instructionIf (retained && !lea) "Exempt §501(c)(5) or (6) agency employee association.",
   filing "Compensation on employment termination.",
   instructionIf (retained && !reward) "Service retention.",
   instructionIf (retained && reward) "Service reward.",
   instructionIf (govt && !q.funding.governmentalExclusiveTrustOrEquivalent) "Funding defect bars qualification.",
   instructionIf valid "Exclusive-benefit trust rules apply.",
   instructionIf valid "Trust exempt under §501(a).",
   optionalAmount ((publicDeferralIncome q).filter (fun _ => valid)),
   instructionIf govt "Count §401(f) custodial accounts and contracts as trusts.",
   instructionIf (govt && !q.funding.militaryDeathBenefits) "Must meet §401(a)(37) benefits rule."]

def deferringPublicStaff (q : PublicDeferralRecord) :=
  List.flatten [publicDeferralTimingRows q, publicExemptionsRows q, ineligiblePublicRows q]

def municipalPlan : PublicDeferralRecord :=
  let plan := (planCase 60 9000).plan
  let d : Payable457 := ⟨⟨2025,4,22⟩,⟨1965,4,30⟩,.retirementWindow,none,false,false,false,false,true,
    175000,0,false,false,42000,8000,false,0,25000,true,0,false,1000,3000⟩
  ⟨plan,d,⟨true,false,true,true,true,none,none,false⟩,.regular,0,false,none,0,true⟩

def schoolLeaving (amount : Nat) : PublicDeferralRecord :=
  let d := municipalPlan.payment
  {municipalPlan with
    compensation := .schoolRetention false true true
    payment := {d with
      amountPaidPretax := 0, otherwiseAvailablePretax := 0
      governmentalDirectOrQualifyingRollover := 0, taxableQualifiedPlanOrigin := 0
      excludible402lPublicSafetyPremium := 0}
    ineligibleDeferralFirstVested := some 2025
    presentValueDeferredNetOfPriorInclusion := amount}

theorem separate_age_limit_and_rollover :
    publicCatchupLimit municipalPlan = 34750 ∧ publicDeferralIncome municipalPlan = some 14000 ∧
    publicDeferralIncome {municipalPlan with otherPlanDeferrals := 1} = none := by decide +kernel

theorem two_public_exceptions :
    currentPublicAcceleration (schoolLeaving 47000) = some 0 ∧
    currentPublicAcceleration (schoolLeaving 48000) = some 1000 ∧
    exemptVolunteerAmount (.volunteer true true 7500) ∧
    !exemptVolunteerAmount (.volunteer true true 7501) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
