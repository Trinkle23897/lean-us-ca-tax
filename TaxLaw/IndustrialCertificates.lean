import TaxLaw.ElectricityBonusTerms
import TaxLaw.IndustrialCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

def byAnniversary (start finish : Date) (months : Nat) :=
  let endDate := ISO.afterMonths start months
  start.valid && finish.valid && endDate.valid && start.stamp ≤ finish.stamp &&
    finish.stamp ≤ endDate.stamp

/-- Direct placed-in-service investment after §49 and §50 limitations.
    Annual property basis may include a construction-progress portion already
    claimed. Both that portion and prior certified investment are tracked. -/
structure ProjectAward where
  submitted : Date
  accepted : Date
  evidenceFiled : Date
  certificationIssued : Date
  placed : Date
  assetService : Date
  noticeOfService : Option Date
  grossAssetBasis : Nat
  basisTakenAsProgress : Nat
  disallowedFinancingBasis : Nat
  designatedInvestment : Nat
  priorCertifiedInvestment : Nat
  builtByClaimant : Bool
  originalUseAcquisition : Bool
  depreciable : Bool
  timelySurvivingAgencyAward : Bool
  amountsAndClosingAgreementReconciled : Bool
  deriving Repr, ToJson, FromJson

def awardKnown (p : ProjectAward) :=
  p.amountsAndClosingAgreementReconciled &&
    [p.submitted,p.accepted,p.evidenceFiled,p.certificationIssued,p.placed,p.assetService].all (·.valid) &&
    p.noticeOfService.all (·.valid) && p.basisTakenAsProgress ≤ p.priorCertifiedInvestment &&
    p.basisTakenAsProgress+p.disallowedFinancingBasis ≤ p.grossAssetBasis &&
    p.priorCertifiedInvestment ≤ p.designatedInvestment
def validOrder (p : ProjectAward) :=
  p.submitted.stamp ≤ p.accepted.stamp && p.accepted.stamp ≤ p.evidenceFiled.stamp &&
    p.evidenceFiled.stamp ≤ p.certificationIssued.stamp &&
    p.certificationIssued.stamp ≤ p.placed.stamp && p.placed.stamp ≤ p.assetService.stamp
def authorizedProject (p : ProjectAward) :=
  awardKnown p && p.timelySurvivingAgencyAward && validOrder p
def assetOK (p : ProjectAward) :=
  authorizedProject p && p.assetService.valid2025 && p.depreciable
def fossilAsset (p : ProjectAward) := assetOK p && (p.builtByClaimant || p.originalUseAcquisition)
def investmentLeft (p : ProjectAward) := p.designatedInvestment-p.priorCertifiedInvestment
def currentInvestment (p : ProjectAward) := p.grossAssetBasis-p.basisTakenAsProgress-p.disallowedFinancingBasis
def eligibleBasis (p : ProjectAward) := min (investmentLeft p) (currentInvestment p)
def limitsMet (p : ProjectAward) (evidence service : Nat) :=
  byAnniversary p.accepted p.evidenceFiled (12*evidence) &&
    byAnniversary p.certificationIssued p.placed (12*service)
def approvedNotice (p : ProjectAward) :=
  p.noticeOfService.any (fun day => p.placed.stamp ≤ day.stamp &&
    byAnniversary p.certificationIssued day 24)
def certifiedAmount (p : ProjectAward) (pct : Nat) :=
  let limits := Production.Certificate.mk (authorizedProject p) (currentInvestment p)
    (investmentLeft p) (byAnniversary p.accepted p.evidenceFiled 24)
    (12*p.placed.year+p.placed.month-(12*p.certificationIssued.year+p.certificationIssued.month))
    (approvedNotice p)
  Production.plantTotal limits pct

theorem project_budget_applied_once (p : ProjectAward) (valid : awardKnown p) :
    eligibleBasis p + p.priorCertifiedInvestment ≤ p.designatedInvestment ∧
    eligibleBasis p + p.basisTakenAsProgress + p.disallowedFinancingBasis ≤ p.grossAssetBasis := by
  simp only [awardKnown,Bool.and_eq_true,decide_eq_true_eq] at valid
  unfold eligibleBasis investmentLeft currentInvestment
  omega

-- §48A(h) applies to both coal and gasification projects.
structure Relocation where
  objectiveConsistent : Bool
  recipientRequests : Bool
  benefitsCaptureFeedTransportAndCustomers : Bool
  increasesCredits : Bool
  wouldDefeatOriginalCertification : Bool
  consultationComplete : Bool
  deriving Repr, ToJson, FromJson

def authorizeMove (x : Relocation) :=
  x.objectiveConsistent && x.recipientRequests && x.benefitsCaptureFeedTransportAndCustomers &&
    !x.increasesCredits && !x.wouldDefeatOriginalCertification && x.consultationComplete
def moveRows (x : Option Relocation) : CreditRows :=
  let applies := fun (p : Relocation → Bool) s => [note (x.any p) s]
  [applies authorizeMove "Amend the certification award and closing agreement.",
   applies Relocation.objectiveConsistent "Consistent with statutory objectives.",
   applies Relocation.recipientRequests "Requested by the award recipient.",
   applies Relocation.benefitsCaptureFeedTransportAndCustomers "Site improves sequestration, feedstock costs and customer access.",
   [requireReview (x.any fun t => !authorizeMove t) "Check credit increase, eligibility at original certification and agency consultation."]]

def fossilPropertyRows (p : ProjectAward) (accepted : Bool) : CreditRows :=
  let n := eligibleBasis p
  [[money accepted n],
   [money (accepted && p.builtByClaimant) n],
   [money (accepted && p.originalUseAcquisition) n],
   [money (accepted && p.depreciable) n],
   [money accepted p.disallowedFinancingBasis,note accepted "Remove basis financed with disqualifying subsidized financing or tax-exempt bonds."],
   [money accepted p.basisTakenAsProgress,note accepted "Remove previously credited expenditures. Separate progress elections require a construction ledger."]]

def testAward : ProjectAward :=
  ⟨⟨2020,11,6⟩,⟨2021,3,15⟩,⟨2022,4,8⟩,⟨2022,5,9⟩,⟨2025,6,3⟩,⟨2025,6,3⟩,
    some ⟨2025,6,4⟩,300000,40000,60000,220000,40000,true,false,true,true,true⟩

end TaxLaw.BusinessCreditsLaw
