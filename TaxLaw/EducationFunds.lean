import TaxLaw.UnrelatedIncome
import TaxLaw.SchoolDistributions
import TaxLaw.FutureAccounts

namespace TaxLaw.TaxExempt
open SourceReading Lean

def tuitionProgram : Article "CA:23711" :=
  ⟨direct Savings.valid (fun p =>
    (Savings.college true p,"program exempt except unrelated business; copy §529(d) report to FTB"))⟩
def ableProgram : Article "CA:23711.4" :=
  ⟨direct Savings.admissible (fun p =>
    (Savings.disability true p,"program exempt except unrelated business"))⟩
def instrumentalityIncome : Article "CA:23711.5" :=
  ⟨direct (fun scholarShareItself : Bool => scholarShareItself)
    (fun _ => "state instrumentality; trust income exempt")⟩

structure EducationContribution where
  cash : Bool
  afterAge18 : Bool
  specialNeeds : Bool
  nonIndividualContributor : Bool
  joint : Bool
  magi : Nat
  priorByThisDonor : Nat
  priorAllDonors : Nat
  deriving Repr, FromJson, ToJson
def contributionCap (q : EducationContribution) :=
  let multiple := if q.joint then 2 else 1
  let span := 15000*multiple
  if q.nonIndividualContributor then 2000 else
    2000*(span-(q.magi-95000*multiple))/span
def roomESA (q : EducationContribution) :=
  if !q.cash || (q.afterAge18 && !q.specialNeeds) then 0
  else min (contributionCap q-q.priorByThisDonor) (2000-q.priorAllDonors)

theorem shared_education_ceiling (x : EducationContribution) (a : x.priorAllDonors ≤ 2000) :
    roomESA x + x.priorAllDonors ≤ 2000 := by unfold roomESA; split <;> omega

structure Education where
  beneficiary : Personal.Input
  annual : Savings.Facts
  educationCostEligibleBoth : Nat
  verifiedNoRolloverChangeOfBeneficiaryOrOtherEffects : Bool
  deriving Repr, ToJson, FromJson

-- Only the common net qualified amount enters the allocation machinery.
-- Do not feed §529-specific K–12, apprenticeship or loan fields to this rule.
def education (q : Education) := Savings.withdrawal ⟨q.beneficiary,
  .tuition q.annual {higherEducation := q.educationCostEligibleBoth},
  q.verifiedNoRolloverChangeOfBeneficiaryOrOtherEffects⟩

inductive AccountEvent where
  | regularCash (q : EducationContribution)
  | distribution (x : Savings.Facts) (netEligible : Nat)
  | agedOut (turns30NotSpecialNeeds noPriorTransfer : Bool) (remainingAtDay30 : Nat)
def treatment (ca : Bool) : AccountEvent → Option (Nat ⊕ Savings.Charge)
  | .regularCash q => if q.priorByThisDonor ≤ q.priorAllDonors then some (.inl (roomESA q)) else none
  | .distribution x q => if Savings.factsOk x then some (.inr (Savings.charge ca x q)) else none
  | .agedOut yes active remaining => if yes && active then some (.inl remaining) else none
def educationAccount : Article "US:530" := ⟨direct (fun _ => true) (treatment false)⟩
def stateESA : Article "CA:23712" := ⟨direct (fun _ => true) (treatment true)⟩

def collegeBill (waive : Bool) : Education :=
  let base := Cases.baseline.base
  let home := base.household
  let younger := {home with head := {home.head with age := 26}}
  let reason : Savings.Exception := if waive then .scholarship else .none
  let waived := if waive then 5000 else 0
  ⟨{Cases.baseline with base := {base with household := younger}},
    ⟨⟨2025,6,11⟩,12000,4800,reason,waived,waived⟩,7000,true⟩

theorem scholarship_tax_effect :
    let s := (collegeBill true).annual
    let t := (collegeBill false).annual
    (Savings.charge false s 7000).taxableEarnings = 2000 ∧
    (Savings.charge true s 7000).additionalTax = 0 ∧
    (Savings.charge false t 7000).additionalTax = 200 ∧
    (Savings.charge true t 7000).additionalTax = 50 := by decide +kernel

structure Youth where
  date : California.Date
  yearTurning18 : Nat
  establishedSSNElectionAndInvestments : Bool
  nonexemptPaid : Nat
  nonexemptToContribute : Nat
  exemptRolloverGeneralOr6434 : Nat

def withinYouth (y : Youth) :=
  Redress.opened y.date.year y.date && y.date.year < 2028 &&
    y.date.year < y.yearTurning18 && y.establishedSSNElectionAndInvestments &&
    y.nonexemptPaid + y.nonexemptToContribute ≤ 5000
def youthIRA : Article "US:530A" :=
  ⟨direct withinYouth (fun y =>
    (y.nonexemptToContribute+y.exemptRolloverGeneralOr6434, "IRA under 408, no 219 deduction"))⟩
theorem no_youth_contributions_2025 (y : Youth) (h : y.date.year = 2025) :
    withinYouth y = false := by simp [withinYouth,Redress.opened,h]

structure ProducerCoop where
  costOrPatronageBasis : Bool
  sellsMember : Nat
  sellsNonmember : Nat
  buysMember : Nat
  buysNonmemberProducers : Nat
  buysNonmemberOther : Nat
  producerOwnershipOrNoStock : Bool
  fixedDividendBP : Nat
  stateLegalRateBP : Nat
  requiredOrReasonableOrNoReserve : Bool

-- Input net of business done for the United States or its agencies.
def farms (c : ProducerCoop) :=
  let others := c.buysNonmemberProducers + c.buysNonmemberOther
  c.costOrPatronageBasis && c.sellsNonmember ≤ c.sellsMember &&
    others ≤ c.buysMember && 100*c.buysNonmemberOther ≤ 15*(others+c.buysMember) &&
    c.producerOwnershipOrNoStock && c.fixedDividendBP ≤ max 800 c.stateLegalRateBP &&
    c.requiredOrReasonableOrNoReserve
def qualifiedFarm : Article "US:521" :=
  ⟨direct farms (fun _ => "exempt subject to Subchapter T, part I")⟩

structure Mutual where
  nonprofitMutualShipProtectionNoInurement : Bool
  taxableInterest : Nat
  taxableDividends : Nat
  taxableRent : Nat
def shipowners : Article "US:526" :=
  ⟨direct Mutual.nonprofitMutualShipProtectionNoInurement
    (fun x => x.taxableInterest+x.taxableDividends+x.taxableRent)⟩
theorem nonproducer_limit (a : ProducerCoop) (h : farms a) :
    100*a.buysNonmemberOther ≤ 15*(a.buysMember+a.buysNonmemberProducers+a.buysNonmemberOther) := by
  simp [farms] at h; omega
end TaxLaw.TaxExempt
