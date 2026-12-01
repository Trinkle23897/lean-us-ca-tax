import TaxLaw.CheckCaliforniaService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

structure Renter where
  fullYearResident : Bool
  unmarriedOrQualifiedJointUnit : Bool
  jointHeadOrSurviving : Bool
  caAGI : Int
  mainHomeRentedDays : Nat
  exemptPremisesDays : Nat
  possessoryTaxOrEquivalentPaid : Bool
  daysWithPersonClaimingRenter : Nat
  eitherSpouseHomeownersExemption : Bool
  remainingTax : Nat
  deriving Repr, ToJson, FromJson


def rentRun (x : Renter) : Outcome Nat :=
  ordinaryWhen (x.fullYearResident && x.unmarriedOrQualifiedJointUnit && !x.eitherSpouseHomeownersExemption &&
      x.mainHomeRentedDays ≥ 183 && x.daysWithPersonClaimingRenter < 183 &&
      (x.possessoryTaxOrEquivalentPaid || x.exemptPremisesDays < 183) &&
      x.caAGI ≤ (if x.jointHeadOrSurviving then 107988 else 53994))
    (min x.remainingTax (if x.jointHeadOrSurviving then 120 else 60))

def rentLaw (x : Renter) : Outcome Nat → Prop :=
  effectLaw ((x.caAGI ≤ 53994 ∨ (x.jointHeadOrSurviving ∧ x.caAGI ≤ 107988)) ∧
      (2*x.exemptPremisesDays ≤ 365 ∨ x.possessoryTaxOrEquivalentPaid) ∧
      2*x.daysWithPersonClaimingRenter ≤ 365 ∧ 2*x.mainHomeRentedDays ≥ 365 ∧
      ¬x.eitherSpouseHomeownersExemption ∧ x.unmarriedOrQualifiedJointUnit ∧ x.fullYearResident)
    fun v => v = (if x.jointHeadOrSurviving then min 120 x.remainingTax else min 60 x.remainingTax)

theorem rent_agrees (x : Renter) (y : Outcome Nat) :
    rentRun x = y ↔ rentLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; cases x.jointHeadOrSurviving <;> simp <;> omega

def rent : Rule := rule rentLaw rentRun rent_agrees ⟨true,true,false,53994,183,180,false,0,false,300⟩

theorem rent_joint_limit :
    rentRun ⟨true,true,true,107988,183,0,false,0,false,300⟩ = .ordinary 120 ∧
    rentRun ⟨true,true,true,107989,183,0,false,0,false,300⟩ = .outside := by decide +kernel


structure Expenditure where
  year : Nat
  corporate : Bool
  statutoryCredit : Nat
  otherwiseAvailableDollars : Nat
  remainingTax : Nat
  chapter2MinimumFranchiseTax : Nat
  deriving Repr, ToJson, FromJson

/-- Section number scaled by 100. This is only the new TMT exception. -/
def transmissionRun (corporate : Bool) (x : Expenditure) : Outcome Nat :=
  ordinaryWhen (x.corporate == corporate && x.year ≥ 2026 && x.year < 2036 &&
    x.statutoryCredit == (if corporate then 2364000 else 1705340))
    (min x.otherwiseAvailableDollars (x.remainingTax - if corporate then x.chapter2MinimumFranchiseTax else 0))

def transmissionLaw (corporate : Bool) (x : Expenditure) :=
  effectLaw (x.corporate = corporate ∧ x.year > 2025 ∧ x.year ≤ 2035 ∧
    ((corporate ∧ x.statutoryCredit = 2364000) ∨ (¬corporate ∧ x.statutoryCredit = 1705340)))
    (fun dollars => dollars = min (if corporate then x.remainingTax-x.chapter2MinimumFranchiseTax
                                   else x.remainingTax) x.otherwiseAvailableDollars)

theorem transmission_agrees (b : Bool) (x : Expenditure) (y : Outcome Nat) :
    transmissionRun b x = y ↔ transmissionLaw b x y := by
  apply effect_agrees
  · cases b <;> simp <;> grind
  · intro n; cases b <;> simp <;> omega

def power (corporate : Bool) : Rule :=
  rule (transmissionLaw corporate) (transmissionRun corporate) (transmission_agrees corporate)
    ⟨2025,corporate,if corporate then 2364000 else 1705340,200,900,800⟩

structure EnergyIncome where
  taxYearBegan : Nat
  corporate : Bool
  electedPayment6417Dollars : Nat
  transferPayment6418Dollars : Nat
  transferredCreditValueReceivedDollars : Nat
  paidToBuyCreditDollars : Nat
  deriving Repr, ToJson, FromJson

def energyRun (corporate : Bool) (x : EnergyIncome) : Outcome (Nat × Nat) :=
  ordinaryWhen (corporate == x.corporate && 2026 ≤ x.taxYearBegan && x.taxYearBegan ≤ 2030)
    (x.electedPayment6417Dollars + x.transferPayment6418Dollars + x.transferredCreditValueReceivedDollars,
     x.paidToBuyCreditDollars)

def energyLaw (corporate : Bool) (x : EnergyIncome) :=
  effectLaw (2025 < x.taxYearBegan ∧ x.taxYearBegan < 2031 ∧ x.corporate = corporate)
    fun (a : Nat × Nat) => a.2 = x.paidToBuyCreditDollars ∧
      a.1 = x.transferredCreditValueReceivedDollars + x.electedPayment6417Dollars + x.transferPayment6418Dollars

theorem energy_agrees (c : Bool) (x : EnergyIncome) (y : Outcome (Nat × Nat)) :
    energyRun c x = y ↔ energyLaw c x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b⟩; simp; omega

def clean (corporate : Bool) : Rule :=
  rule (energyLaw corporate) (energyRun corporate) (energy_agrees corporate) ⟨2025,corporate,0,0,3000,2700⟩

structure BusinessMix where
  agriculture : Nat
  extraction : Nat
  financialAndSavings : Nat
  other : Nat
  deriving Repr, ToJson, FromJson


def apportionRun (x : BusinessMix) : Outcome Bool :=
  ordinaryWhen (true)
    (decide (x.agriculture+x.extraction > x.financialAndSavings+x.other))

def apportionLaw (x : BusinessMix) : Outcome Bool → Prop :=
  effectLaw (True)
    fun v => v ↔ 2*(x.agriculture+x.extraction) > x.agriculture+x.extraction+x.financialAndSavings+x.other

theorem apportion_agrees (x : BusinessMix) (y : Outcome Bool) :
    apportionRun x = y ↔ apportionLaw x y := by
  apply effect_agrees
  · simp
  · intro v; rw [bool_equivalence]; simp; omega

def apportion : Rule := rule apportionLaw apportionRun apportion_agrees ⟨100000,0,45000,55000⟩


structure GovernmentDisbursement where
  naturalPerson : Bool
  authorizingGovernmentCodeSection : Nat
  actualAmountReceived : Nat
  deriving Repr, ToJson, FromJson


def disbursementRun (x : GovernmentDisbursement) : Outcome Nat :=
  ordinaryWhen (x.authorizingGovernmentCodeSection == 15990 && x.naturalPerson)
    (x.actualAmountReceived)

def disbursementLaw (x : GovernmentDisbursement) : Outcome Nat → Prop :=
  effectLaw (x.naturalPerson ∧ x.authorizingGovernmentCodeSection = 15990)
    fun v => v = x.actualAmountReceived

theorem disbursement_agrees (x : GovernmentDisbursement) (y : Outcome Nat) :
    disbursementRun x = y ↔ disbursementLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; exact eq_comm

def disbursement : Rule := rule disbursementLaw disbursementRun disbursement_agrees ⟨true,15990,1000⟩

theorem future_exclusion_and_closed_2025_window :
    energyRun false ⟨2025,false,0,0,3000,2700⟩ = .outside ∧
    energyRun false ⟨2026,false,0,0,3000,2700⟩ = .ordinary (3000,2700) ∧
    transmissionRun true ⟨2026,true,2364000,1000,840,800⟩ = .ordinary 40 :=
  by decide +kernel

end TaxLaw.CheckCalifornia.Recent
