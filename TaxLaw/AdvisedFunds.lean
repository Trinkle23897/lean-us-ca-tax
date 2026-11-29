import TaxLaw.CharityEquipment

namespace TaxLaw.Charity
open Lean

/-! IRC §§4958,4966,4967. Annual giving and later distributions are
    independent events. Whole-dollar taxable bases, exact taxes in
    cents. Joint-and-several assessments are reported once per group. -/
structure Fund where
  sponsor170cNonGovernmentIgnoringDomesticNoPrivateFoundation : Bool
  separatelyIdentifiedByDonor : Bool
  ownedAndControlledBySponsor : Bool
  donorOrAppointeeHasOrExpectsAdviceByReasonOfDonation : Bool
  servesOnlySingleIdentifiedEntity : Bool
  adviceForIndividualTravelStudyOrSimilar : Bool
  onlyAsMemberOfSponsorAppointedCommittee : Bool
  noDirectOrIndirectControlByDonorsAppointeesOrRelated : Bool
  allGrantsObjectivePreapproved4945g : Bool
  secretaryActuallyExemptedEligibleFund : Bool
  deriving Repr, ToJson, FromJson

def advisedFund (f : Fund) :=
  f.sponsor170cNonGovernmentIgnoringDomesticNoPrivateFoundation &&
    f.separatelyIdentifiedByDonor && f.ownedAndControlledBySponsor &&
    f.donorOrAppointeeHasOrExpectsAdviceByReasonOfDonation &&
    !f.servesOnlySingleIdentifiedEntity && !f.secretaryActuallyExemptedEligibleFund &&
    !(f.adviceForIndividualTravelStudyOrSimilar && f.onlyAsMemberOfSponsorAppointedCommittee &&
      f.noDirectOrIndirectControlByDonorsAppointeesOrRelated && f.allGrantsObjectivePreapproved4945g)

def adviser (hasAdvisoryRights familyUnder4958 : Bool) (indirectControlBps : Nat) :=
  hasAdvisoryRights || familyUnder4958 || indirectControlBps > 3500

def disqualifiedSupport (nonIntegratedIII typeIorIIorIntegratedIII donorControlsSupported
    foundInappropriateByRegulation : Bool) :=
  nonIntegratedIII || (typeIorIIorIntegratedIII && (donorControlsSupported || foundInappropriateByRegulation))

inductive Recipient where
  | naturalPerson | sponsor | otherFund | organization170A (disqualifiedSupporting : Bool) | other
  deriving DecidableEq, Repr, ToJson, FromJson

def taxable4966 (toWhom : Recipient) (charitablePurpose expenditureResponsibility : Bool) :=
  match toWhom with
  | .naturalPerson => true
  | .sponsor | .otherFund | .organization170A false => false
  | _ => !charitablePurpose || !expenditureResponsibility

theorem grants (c r : Bool) :
    taxable4966 .naturalPerson c r = true ∧ taxable4966 .sponsor c r = false ∧
    taxable4966 .otherFund c r = false ∧ taxable4966 (.organization170A false) c r = false ∧
    (taxable4966 (.organization170A true) c r = false ↔ c = true ∧ r = true) := by
  simp [taxable4966]

structure Fee where
  principalCents : Nat
  managerCents : Nat
  additionalCents : Nat
  deriving Repr, DecidableEq, ToJson

def noneOwed : Fee := ⟨0,0,0⟩

def excessTransaction (applies knowingManager excuseNotWillfulAndReasonable causeUncorrected : Bool)
    (excess : Nat) : Fee :=
  if !applies then noneOwed else
  ⟨25*excess,if knowingManager && !excuseNotWillfulAndReasonable then min 2000000 (10*excess) else 0,
   if causeUncorrected then 200*excess else 0⟩

def taxablePayment (daf coveredGrantTo4958f7 : Bool) (paid consideration : Nat) :=
  if daf && coveredGrantTo4958f7 then paid else paid-consideration

theorem whole_payment (payment fairReturn : Nat) (knows reason : Bool) :
    taxablePayment true true payment fairReturn = payment ∧
    (excessTransaction true knows reason true payment).additionalCents = 200*payment ∧
    (excessTransaction true knows reason false payment).additionalCents = 0 := by
  simp [taxablePayment,excessTransaction]

structure Grant where
  fund : Fund
  recipient : Recipient
  amount : Nat
  charitablePurpose : Bool
  expenditureResponsibility4945h : Bool
  distributionKnowingManagers : Nat
  advisedBy4958f7 : Bool
  moreThanIncidentalBenefitTo4958f7 : Nat
  benefitKnowingManagers : Nat
  imposed4958 : Bool
  deriving Repr, ToJson, FromJson

def activeDistribution (g : Grant) :=
  advisedFund g.fund && taxable4966 g.recipient g.charitablePurpose g.expenditureResponsibility4945h

def distribution (g : Grant) : Fee :=
  if activeDistribution g then
    ⟨20*g.amount, if g.distributionKnowingManagers > 0 then min 1000000 (5*g.amount) else 0,0⟩
  else noneOwed

def prohibitedBenefit (g : Grant) :=
  advisedFund g.fund && g.advisedBy4958f7 && 0 < g.moreThanIncidentalBenefitTo4958f7

def benefitFee (g : Grant) : Fee :=
  let n := g.moreThanIncidentalBenefitTo4958f7
  ⟨125*n, if g.benefitKnowingManagers > 0 then min 1000000 (10*n) else 0,0⟩

def benefit (g : Grant) :=
  if prohibitedBenefit g && !g.imposed4958 then benefitFee g else noneOwed

theorem separate_manager_caps (g : Grant) :
    (distribution g).managerCents ≤ 1000000 ∧ (benefit g).managerCents ≤ 1000000 := by
  constructor
  · unfold distribution noneOwed; split <;> simp <;> grind
  · unfold benefit benefitFee noneOwed; split <;> simp <;> grind

structure FundCharges where
  qualifiesAsFund : Bool
  sponsor4966 : Fee
  advisersRecipients4967 : Fee
  deriving DecidableEq, Repr, ToJson

def charges (g : Grant) : FundCharges :=
  ⟨advisedFund g.fund,distribution g,benefit g⟩

def allocationSample (imposed : Bool) : Grant :=
  let f := Fund.mk true true true true false false false false false false
  ⟨f,.organization170A false,45000,true,true,0,true,5000,2,imposed⟩

/-- Separate reporting to donor and Secretary. Disposition reporting
    thresholds aggregate similar gifts across donees. -/
structure DoneeRecords where
  deductionClaimed : Bool
  publiclyTraded : Bool
  totalSimilarItems : Nat
  disposedWithinThreeYears : Bool
  relatedUseOfApplicablePropertyCertified : Bool
  qualifiedIPDoneeYearIntersectsTenYears : Bool

def report6050L (r : DoneeRecords) :=
  let disposition := r.deductionClaimed && !r.publiclyTraded &&
    r.totalSimilarItems > 5000 && r.disposedWithinThreeYears
  let ip := r.qualifiedIPDoneeYearIntersectsTenYears
  (disposition,disposition && r.relatedUseOfApplicablePropertyCertified,ip,disposition || ip)

structure Exchange where
  nongovernment170c : Bool
  partlyConsideration : Bool
  exemptIntangibleReligiousOnly : Bool
  valueReceived : Nat
  estimatedBenefit : Nat

def noticeDue (p : Exchange) :=
  p.nongovernment170c && p.partlyConsideration && !p.exemptIntangibleReligiousOnly && p.valueReceived > 75

def penaltyForOneEvent (nonexcusedFailures : Nat) := min 5000 (10*nonexcusedFailures)

theorem donor_statements (x : Exchange) (lost : Nat) :
    (x.valueReceived ≤ 75 → noticeDue x = false) ∧
    (500 ≤ lost → penaltyForOneEvent lost = 5000) := by
  simp [noticeDue,penaltyForOneEvent]; grind

end TaxLaw.Charity
