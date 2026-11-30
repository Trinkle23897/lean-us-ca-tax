import TaxLaw.ReadingEveryParagraph
import TaxLaw.EarningsTests
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open TaxCode.Individual
open ExtraPay (Worker Tip Shift)

inductive PaySection where
  | tippedOccupation (returnFacts : EarnedPay)
  | premiumWork (returnFacts : EarnedPay)
  deriving Repr,ToJson,FromJson

inductive WageEffect where
  | deduction (dollars : Int)
  | ceiling (dollars : Int)
  | reduction (dollars : Int)
  | addbacksIncluded (magi : Int)
  | perBusiness (allowable : List Nat)
  | perPayment (qualifies : List Bool)
  | federalPremiumInTwelfths (amounts : List Nat)
  | earnersWithSSN (earners : List Bool)
  | rule (instruction : String)
  deriving Repr,ToJson,DecidableEq

def recipients (p : ExtraPay.Pair) := p.head :: p.spouse.toList
def reportedTips (p : ExtraPay.Pair) : List (Bool × Tip) :=
  ((recipients p).flatMap (·.sources)).flatMap
     (fun s => s.tips.map (fun t => (s.netBefore224.isNone,t)))
def payments (p : ExtraPay.Pair) := (recipients p).flatMap (·.overtime)

def payLimitRows (x : EarnedPay) (tip : Bool) : List (List (Norm WageEffect)) :=
  let p := payPair x
  let openYear := eligibleYears x
  [[clause openYear (p.filing = .mfs) (.deduction (payAllowance tip x))],
   [clause openYear False (.ceiling (capForPay tip p.filing))],
   [clause openYear False (.reduction (B.tipsReduction p.filing p.modifiedAGI))],
   [clause openYear False (.addbacksIncluded p.modifiedAGI)]]

def prerequisites (x : EarnedPay) (tip : Bool) : List (List (Norm WageEffect)) :=
  let p := payPair x
  let active := eligibleYears x
  [[clause active False (.earnersWithSSN ((recipients p).map (·.validEmploymentSSNOnReturn)))],
   [clause active False (.rule "Use taxpayer's employment-valid SSN issued within the §24(h)(7) period.")],
   [clause (active ∧ p.filing = .mfs) False (.deduction 0)],
   [clause True False (.rule (if tip then "Secretary shall prevent reclassification as tips and abuse."
                else "Secretary shall implement §225 and prevent abuse."))],
   [clause (x.startingYear>2028) False (.deduction 0)]]

def tipRequirement (x : EarnedPay) (test : Bool → Tip → Bool) :=
  clause (eligibleYears x) False
    (WageEffect.perPayment ((reportedTips (payPair x)).map (fun (employee,t) => test employee t)))

def assessExtra : PaySection → Plan WageEffect
 | .tippedOccupation x =>
   let jobs := (recipients (payPair x)).flatMap (·.sources)
   ⟨"US:224",payLimitRows x true ++ [
      [clause (eligibleYears x) False (.perBusiness ((jobs.filter (·.netBefore224.isSome)).map ExtraPay.qualifying))],
      [clause (eligibleYears x) False (.rule "Apply definitions for this section.")],
      [tipRequirement x (fun _ t => ExtraPay.listed t.code && t.workMatchesDescription && ExtraPay.cash t)],
      [tipRequirement x ExtraPay.qualifyingTip],
      [tipRequirement x (fun _ t => t.voluntaryNegotiationFreeChosenByPayor)],
      [tipRequirement x (fun _ t => !t.specifiedServiceBusiness || t.confirmedTransitionRelief)],
      [tipRequirement x (fun _ t => !t.recharacterizedOrDisqualifiedServices && !t.employerUltimatePayorOrDirectOwnershipBar)],
      [clause (eligibleYears x ∧ jobs.any (·.netBefore224.isNone)) False
        (.rule "For employees test whether the employer carries on a specified service trade or business.")],
      [tipRequirement x (fun employee t => ExtraPay.cash t && (!t.shared || (employee && !t.managerOrSupervisor)))]
      ] ++ prerequisites x true⟩
 | .premiumWork x =>
   let paid := payments (payPair x)
   ⟨"US:225",payLimitRows x false ++ [
      [clause (eligibleYears x) False (.federalPremiumInTwelfths (paid.map ExtraPay.premium))],
      [clause (eligibleYears x) False (.perPayment (paid.map (fun s => !s.qualifiedTip)))]
      ] ++ prerequisites x false⟩

theorem loss_business_stays_separate (t : List Tip) (other : List ExtraPay.Service)
    (loss : Int) (h : loss ≤ 0) :
     (ExtraPay.amounts ⟨true,⟨t,some loss⟩::other,[]⟩).1 = (other.map ExtraPay.qualifying).sum := by
    have nilProfit : loss.toNat=0 := by omega
    simp [ExtraPay.amounts,ExtraPay.qualifying,nilProfit]

theorem protected_tax_year (tip : Bool) (s : EarnedPay) (earlyOrLate : s.startingYear<2025 ∨ s.startingYear>2028) :
    payAllowance tip s = 0 := by
  have h : eligibleYears s = false := by simp [eligibleYears]; omega
  simp [payAllowance,h]


abbrev PaySectionOutcome := Judgments WageEffect
abbrev payBoostRule := readPlan assessExtra

theorem payBoost_cases (k : String) (x : PaySection) (v : PaySectionOutcome) :
    resolve (payBoostRule k) x=some v ↔ permits (payBoostRule k) x v :=
  prescribed_effect (payBoostRule k) x v
end TaxLaw.HouseholdCreditsLaw
