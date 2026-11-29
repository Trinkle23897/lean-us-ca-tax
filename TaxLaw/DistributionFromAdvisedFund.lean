import TaxLaw.SchoolEquipmentAndTickets
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
deriving instance Repr,ToJson,FromJson for ExcessBenefit

def netBenefitTax (x : ExcessBenefit) :=
  if x.coveredPersonAndEvent then assessment x !x.correctedWithinTaxablePeriod else noneOwed

theorem amount_and_correction (x : ExcessBenefit) (v : Fee) :
    some (netBenefitTax x)=some v ↔
     let excess := if x.entireAmountCoveredTransfer then x.transfer else x.transfer-x.consideration
     (¬x.coveredPersonAndEvent → v=noneOwed) ∧
     (x.coveredPersonAndEvent → v.principalCents=25*excess ∧
       (v.managerCents=if x.knowingParticipation ∧ ¬x.notWillfulWithReasonableCause then
          min 2000000 (10*excess) else 0) ∧
       (v.additionalCents=if x.correctedWithinTaxablePeriod then 0 else 200*excess)) := by
  obtain ⟨a,b,c⟩ := v
  simp [netBenefitTax,assessment,excessTransaction,taxablePayment];grind

def SponsorTaxApplies (x : Grant) : Prop :=
  advisedFund x.fund ∧ (x.recipient=.naturalPerson ∨
    ((x.recipient=.other ∨ x.recipient=.organization170A true) ∧
      ¬(x.charitablePurpose ∧ x.expenditureResponsibility4945h)))

theorem natural_person_and_exceptions (x : Grant) :
    activeDistribution x ↔ SponsorTaxApplies x := by
  cases h : x.recipient <;> simp [SponsorTaxApplies,activeDistribution,taxable4966,h]
  rename_i disqualified
  cases disqualified <;> simp <;> grind
  all_goals grind

/-- A joint manager assessment is charged once, even with multiple managers. -/
def sponsorAssessment (x : Grant) :=
  (distribution x, activeDistribution x && x.distributionKnowingManagers>1)

theorem single_sponsor_charge (x : Grant) (v : Fee × Bool) :
    some (sponsorAssessment x)=some v ↔
      (¬SponsorTaxApplies x → v=(noneOwed,false)) ∧
      (SponsorTaxApplies x →
        v.1.principalCents=20*x.amount ∧ v.1.additionalCents=0 ∧
        v.1.managerCents=(if x.distributionKnowingManagers=0 then 0 else min 1000000 (5*x.amount)) ∧
        (v.2=true ↔ 1<x.distributionKnowingManagers)) := by
  rcases v with ⟨⟨a,b,c⟩,j⟩
  simp only [←natural_person_and_exceptions,sponsorAssessment,distribution]
  grind

structure DAFAdvice where
  grant : Grant
  /-- Distinct §4958(f)(7) persons advising or receiving the benefit. -/
  liableAdvisersAndRecipients : Nat
  deriving Repr,ToJson,FromJson

def adviceAssessment (x : DAFAdvice) : Option (Fee × Bool × Bool) :=
  let covered := prohibitedBenefit x.grant && !x.grant.imposed4958
  if covered && x.liableAdvisersAndRecipients==0 then none else
  some (benefit x.grant,covered && x.liableAdvisersAndRecipients>1,covered && x.grant.benefitKnowingManagers>1)

theorem no_cumulative_advice_tax (x : DAFAdvice) (v : Fee × Bool × Bool) :
    adviceAssessment x=some v ↔
     let g := x.grant
     let n := g.moreThanIncidentalBenefitTo4958f7
     let active := advisedFund g.fund ∧ g.advisedBy4958f7 ∧ 0<n ∧ ¬g.imposed4958
     (¬active → v=(noneOwed,false,false)) ∧
     (active → x.liableAdvisersAndRecipients>0 ∧ v.1.principalCents=125*n ∧
       v.1.additionalCents=0 ∧ v.1.managerCents=(if g.benefitKnowingManagers=0 then 0 else min 1000000 (10*n)) ∧
       (v.2.1=true ↔ 1<x.liableAdvisersAndRecipients) ∧ (v.2.2=true ↔ 1<g.benefitKnowingManagers)) := by
  rcases v with ⟨⟨a,b,c⟩,k,j⟩
  have status : (prohibitedBenefit x.grant && !x.grant.imposed4958) ↔
    advisedFund x.grant.fund ∧ x.grant.advisedBy4958f7 ∧
    0<x.grant.moreThanIncidentalBenefitTo4958f7 ∧ ¬x.grant.imposed4958 := by
      simp [prohibitedBenefit,and_assoc]
  simp only [←status,adviceAssessment,benefit]
  cases h : (prohibitedBenefit x.grant && !x.grant.imposed4958) <;> simp [benefitFee] <;> grind

def grantToPerson : Grant :=
  {allocationSample false with recipient := .naturalPerson, distributionKnowingManagers := 3, amount := 300000}
def adviceYear (otherTax : Bool) : DAFAdvice := ⟨allocationSample otherTax,2⟩
end TaxLaw.AnnualTaxLaw
