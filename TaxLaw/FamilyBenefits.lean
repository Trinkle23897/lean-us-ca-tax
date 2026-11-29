import TaxLaw.EmployerHealthPlan
import TaxLaw.BusinessDays

namespace TaxLaw.HealthPay
open SourceReading

structure Gift where
  giftBequestDeviseOrInheritance : Bool
  transferredByOrForEmployerToEmployee : Bool
  totalValue : Nat
  incomePortionIncludingSubchapterJ : Nat

def giftPart (x : Gift) :=
  if x.transferredByOrForEmployerToEmployee then 0 else x.totalValue-x.incomePortionIncludingSubchapterJ

def gift : Article "US:102" := ⟨direct (fun x => x.giftBequestDeviseOrInheritance &&
  x.incomePortionIncludingSubchapterJ ≤ x.totalValue) giftPart⟩

structure Asset where
  stateLicensedAnnuityOrUSObligation : Bool
  designatedToFund : Bool
  reasonablyRelatedDatesAndNoExcessPayment : Bool
  purchased : Date
  cost : Nat
  reductionAllocated : Nat

def funded (d : Date) (x : Asset) :=
  x.stateLicensedAnnuityOrUSObligation && x.designatedToFund &&
    x.reasonablyRelatedDatesAndNoExcessPayment && x.purchased.valid &&
    civilDay d ≤ civilDay x.purchased + 60 && civilDay x.purchased ≤ civilDay d + 60 &&
    x.reductionAllocated ≤ x.cost

structure Assignment where
  date : Date
  fromPartyForPhysicalDamagesOrWorkersComp : Bool
  fixedUnchangeablePeriodicNoIncreasedObligation : Bool
  exempt104a1Or2 : Bool
  amountForAssumption : Nat
  funding : List Asset

def credit (x : Assignment) := min x.amountForAssumption (x.funding.map Asset.cost).sum
def agreed (x : Assignment) :=
  x.date.valid && x.fromPartyForPhysicalDamagesOrWorkersComp &&
  x.fixedUnchangeablePeriodicNoIncreasedObligation && x.exempt104a1Or2 &&
  x.funding.all (funded x.date) && credit x == (x.funding.map Asset.reductionAllocated).sum

structure Funded where
  excluded : Nat
  remainingBases : List Nat
  gainsOrdinary : Bool
  ignoreEnhancedCreditorRightsForTiming : Bool

def reduced (x : Assignment) : Funded :=
  ⟨credit x,x.funding.map (fun a => a.cost-a.reductionAllocated),true,true⟩

private theorem costSum (xs : List Asset) (d : Date) (h : xs.all (funded d) = true) :
    (xs.map (fun a => a.cost-a.reductionAllocated)).sum + (xs.map Asset.reductionAllocated).sum =
    (xs.map Asset.cost).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have rest := ih h.2
    have first := h.1
    simp only [funded,Bool.and_eq_true,decide_eq_true_eq] at first
    simp only [List.map_cons,List.sum_cons]; omega

theorem qualified_basis (x : Assignment) (h : agreed x = true) :
    (reduced x).remainingBases.sum + (reduced x).excluded = (x.funding.map Asset.cost).sum := by
  simp only [agreed,Bool.and_eq_true,beq_iff_eq] at h
  have a := costSum x.funding x.date h.1.2
  simp only [reduced]; omega

def periodic : Article "US:130" := ⟨direct agreed reduced⟩

/-- For a single period. Input lists include one aggregate payment
    per person, ordered after the provider identifies the qualifying
    group. Ordinary and difficulty payments are distinct. -/
structure Care where
  stateProgramQualifiedPayerPlacementInProvidersHome : Bool
  designatedDifficultyAndAdditionalCareRequiredByState : Bool
  difficulty : Bool
  under19 : List Nat
  age19up : List Nat

def fosterAmount (x : Care) :=
  (if x.difficulty then x.under19.take 10 else x.under19).sum + (x.age19up.take 5).sum

theorem no_minor_ceiling_ordinary (x : Care) (d : x.difficulty = false) :
    fosterAmount x ≥ x.under19.sum := by simp [fosterAmount,d]

def foster : Article "US:131" := ⟨direct
  (fun x => x.stateProgramQualifiedPayerPlacementInProvidersHome &&
    (!x.difficulty || x.designatedDifficultyAndAdditionalCareRequiredByState)) fosterAmount⟩

structure Advantage where
  medicareOnlyMSAs : Bool
  priorDec31Assets : Nat
  deductibleJan1 : Nat
  HHSqualifiedPaid : Nat
  /-- Aggregate, including distribution-date FMV of property. Remove
      erroneous HHS corrections, same-owner direct transfers and
      qualified care of this holder. -/
  nonqualifiedBeforeDeathOrDisability : Nat
  otherNonqualified : Nat
  inheritedBySpouse : Bool

inductive MSA
  | spouseUnder220
  | reportByJan31 (excludeHHS includeDollars extraTaxTenths : Nat)
  deriving DecidableEq

def extraTax (x : Advantage) :=
  5*x.nonqualifiedBeforeDeathOrDisability - (5*x.priorDec31Assets-3*x.deductibleJan1)
def statement (x : Advantage) : MSA :=
  if x.inheritedBySpouse then .spouseUnder220 else
    .reportByJan31 x.HHSqualifiedPaid (x.nonqualifiedBeforeDeathOrDisability+x.otherNonqualified)
      (extraTax x)

theorem half_limit (x : Advantage) :
    extraTax x ≤ 5*x.nonqualifiedBeforeDeathOrDisability ∧
    (extraTax x = 0 ↔ 5*x.nonqualifiedBeforeDeathOrDisability ≤ 5*x.priorDec31Assets-3*x.deductibleJan1) :=
  by unfold extraTax; omega

def insurance : Article "US:138" := ⟨direct Advantage.medicareOnlyMSAs statement⟩

inductive Payment
  | specialSocialSecurity1860D22 | federalInterestOnIRS5317c2RecoveryDueTo5324 |
    premiumARPA9501a1EligibleUnderA3
  deriving DecidableEq

def matchPayment (p : Payment) := direct (fun x : Payment × Nat => x.1 == p) Prod.snd
def subsidy : Article "US:139A" := ⟨matchPayment .specialSocialSecurity1860D22⟩
def returnedInterest : Article "US:139H" := ⟨matchPayment .federalInterestOnIRS5317c2RecoveryDueTo5324⟩
def premiumRelief : Article "US:139I" := ⟨matchPayment .premiumARPA9501a1EligibleUnderA3⟩

end TaxLaw.HealthPay
