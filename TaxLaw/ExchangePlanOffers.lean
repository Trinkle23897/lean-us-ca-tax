import TaxLaw.DeductibleExpenses
import TaxLaw.PremiumMonths

namespace TaxLaw.IncomeDeductionsLaw
open Lean

/-- Lowest required annual contribution for a plan the person may enroll in.
    For a relative use the family offer, even when self-only is affordable
    for the employee. Employer safe harbors under §4980H are separate. -/
structure JobCoverage where
  planYearBeganIn2024 : Bool
  annualSelfOnlyCents : Nat
  annualFamilyCents : Nat
  relatedIndividual : Bool
  employerPlanShareBps : Nat
  substantialHospitalAndPhysicianCoverage : Bool
  validExchangeUnaffordabilityDetermination : Bool
  enrolled : Bool
  deriving Repr, ToJson, FromJson

def contributionBps (offer : JobCoverage) := if offer.planYearBeganIn2024 then 839 else 902
def requiredCost (offer : JobCoverage) :=
  if offer.relatedIndividual then offer.annualFamilyCents else offer.annualSelfOnlyCents
def unaffordable (income : Nat) (offer : JobCoverage) :=
  offer.validExchangeUnaffordabilityDetermination ||
    requiredCost offer * 100 > income * contributionBps offer
def minimumValue (offer : JobCoverage) :=
  offer.employerPlanShareBps ≥ 6000 && offer.substantialHospitalAndPhysicianCoverage
def barsCredit (income : Nat) (offer : JobCoverage) :=
  offer.enrolled || (!unaffordable income offer && minimumValue offer)
theorem enrolling_overrides_failed_offer (income : Nat) (o : JobCoverage) :
    (o.enrolled → barsCredit income o) ∧
    (¬o.enrolled → unaffordable income o → ¬barsCredit income o) := by
  simp only [barsCredit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  grind

/-- Amounts for the months offered, prorated if necessary. IRS Pub. 974
    Worksheet N tests the self-only amount. Worksheet Q subtracts the
    actual amount, including family benefits. -/
structure SmallEmployerHRA where
  monthsOffered : Nat
  selfOnlyBenefitCents : Nat
  actualBenefitCents : Nat
  selfOnlySecondSilverCents : Nat
  deriving Repr, ToJson, FromJson

def validHra (h : SmallEmployerHRA) := 1 ≤ h.monthsOffered && h.monthsOffered ≤ 12
def unmatchedCost (h : SmallEmployerHRA) :=
  h.monthsOffered*h.selfOnlySecondSilverCents - h.selfOnlyBenefitCents
def affordableHRA (income : Nat) (h : SmallEmployerHRA) :=
  validHra h && 1200*unmatchedCost h ≤ 902*income*h.monthsOffered

def adjustForHRA (income tentative : Nat) (hra : Option SmallEmployerHRA) :=
  match hra with
  | none => tentative
  | some h =>
    if !validHra h || affordableHRA income h then 0
    else
      let scale := 100*h.monthsOffered
      min tentative (DRD.ratio 1 scale (scale*tentative-h.actualBenefitCents))

theorem reimbursement_does_not_increase_credit (hi n : Nat) (h : Option SmallEmployerHRA) :
    adjustForHRA hi n h ≤ n := by
  cases h <;> simp only [adjustForHRA]
  · omega
  · split <;> omega

theorem self_only_for_affordability (h : SmallEmployerHRA) (income familyBenefit : Nat) :
    affordableHRA income {h with actualBenefitCents := familyBenefit} = affordableHRA income h := rfl

def offerAt (n : Nat) : JobCoverage := ⟨false,n,1200000,false,6000,true,false,false⟩
theorem one_cent_at_nine_point_zero_two :
    barsCredit 50000 (offerAt 451000) ∧
    ¬barsCredit 50000 (offerAt 451001) ∧
    ¬barsCredit 50000 {(offerAt 451000) with relatedIndividual := true} ∧
    ¬barsCredit 50000 {(offerAt 451000) with employerPlanShareBps := 5999} := by decide +kernel

theorem two_distinct_hra_benefits :
    let h := SmallEmployerHRA.mk 6 30000 60000 70000
    adjustForHRA 60000 275 (some h) = 175 ∧
    adjustForHRA 60000 275 (some {h with actualBenefitCents := 180000}) = 0 ∧
    affordableHRA 60000 {h with selfOnlySecondSilverCents := 50100} ∧
    ¬affordableHRA 60000 {h with selfOnlySecondSilverCents := 50101} := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
