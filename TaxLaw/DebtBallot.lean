import TaxLaw.RollExtension
import TaxLaw.TaxReimbursement
namespace TaxLaw.CountyCharge
open Lean
open California

/-- A school, community college district or county education
    office bond ballot. These are requirements OF the proposition.
    Actual use of proceeds and issuance limits are separate. -/
structure Facility where
  qualifiedIssuerAndFacilityWork : Bool
  voteNotBeforeAmendment : Bool
  facilityPurposesOnly : Bool
  projectsListedAndSafetyClassSizeITCertified : Bool
  annualIndependentPerformanceAuditRequired : Bool
  annualIndependentFinancialAuditUntilSpentRequired : Bool
  deriving ToJson, FromJson, DecidableEq, Repr

def accountable (s : Facility) :=
  s.qualifiedIssuerAndFacilityWork && s.voteNotBeforeAmendment && s.facilityPurposesOnly &&
  s.projectsListedAndSafetyClassSizeITCertified && s.annualIndependentPerformanceAuditRequired &&
  s.annualIndependentFinancialAuditUntilSpentRequired

structure Debt where
  voterApproval : Date
  debtApprovedByVoters : Bool
  bondedAcquisitionOrImprovement : Bool
  ballotsOnProposition : Nat
  affirmative : Nat
  facilityBond? : Option Facility
  authorizationOutside93c : Bool
  necessaryAuthorizedRatePPM : Nat
  deriving ToJson, FromJson, Repr

def consent (x : Debt) (num den : Nat) :=
  x.affirmative ≤ x.ballotsOnProposition && x.ballotsOnProposition > 0 &&
    num*x.ballotsOnProposition ≤ den*x.affirmative

-- No contribution for an unverified levy. Dates differ in the
-- Constitution, in §93(c) and in the *unsecured* rule §2237.5.
def older (x : Debt) := x.voterApproval.stamp < 19780701 && x.debtApprovedByVoters

def qualifiesBond (x : Debt) :=
  x.debtApprovedByVoters && x.bondedAcquisitionOrImprovement && consent x 2 3

def schoolChoice (x : Debt) :=
  x.debtApprovedByVoters && x.facilityBond?.any accountable && consent x 55 100

def constitutional (x : Debt) :=
  older x || (x.voterApproval.stamp ≥ 19780701 && qualifiesBond x) || schoolChoice x

def permitted93c (x : Debt) := x.voterApproval.stamp > 19860604 && qualifiesBond x

def admitted (x : Debt) :=
  x.voterApproval.valid && x.voterApproval.year ≤ 2025 &&
    x.affirmative ≤ x.ballotsOnProposition &&
    !(x.facilityBond?.any Facility.voteNotBeforeAmendment && x.voterApproval.stamp ≤ 20001107) &&
    constitutional x && (older x || permitted93c x || x.authorizationOutside93c)

theorem votes_required (x : Debt) :
    permitted93c x = true ↔ x.voterApproval.stamp > 19860604 ∧ x.debtApprovedByVoters ∧
      x.bondedAcquisitionOrImprovement ∧ 0 < x.ballotsOnProposition ∧
      x.affirmative ≤ x.ballotsOnProposition ∧ 2*x.ballotsOnProposition ≤ 3*x.affirmative := by
  simp [permitted93c,qualifiesBond,consent]; grind

theorem facility_votes (q : Debt) (s : Facility) (f : q.facilityBond? = some s) :
    schoolChoice q = true ↔
      q.debtApprovedByVoters ∧ s.qualifiedIssuerAndFacilityWork ∧ s.voteNotBeforeAmendment ∧
      s.facilityPurposesOnly ∧ s.projectsListedAndSafetyClassSizeITCertified ∧
      s.annualIndependentPerformanceAuditRequired ∧ s.annualIndependentFinancialAuditUntilSpentRequired ∧
      0 < q.ballotsOnProposition ∧ q.affirmative ≤ q.ballotsOnProposition ∧
      55*q.ballotsOnProposition ≤ 100*q.affirmative := by
  simp [schoolChoice,consent,accountable,f]; grind

theorem need_authority (x : Debt) (inBill : admitted x) :
    constitutional x ∧ ((older x = false ∧ permitted93c x = false) → x.authorizationOutside93c) := by
  simp only [admitted] at inBill
  grind

-- Compare only this debt-rate add-on. The constitutional rule
-- for an unsecured roll and the preceding year's levy are separate.
def lastRate (x : Debt) (prior : Nat) : LevyAuthority.DebtRate :=
  ⟨x.voterApproval,x.debtApprovedByVoters,x.bondedAcquisitionOrImprovement,
    x.affirmative,x.ballotsOnProposition,prior⟩

theorem june_four (x : Debt) (day : x.voterApproval.stamp = 19860604)
    (votes : qualifiesBond x) (prior : Nat) :
    constitutional x ∧ permitted93c x = false ∧
    LevyAuthority.addedRate (lastRate x prior) = prior := by
  simp [constitutional,permitted93c,day,votes,lastRate,LevyAuthority.addedRate]
  simp [qualifiesBond,consent] at votes
  grind

-- Statutory distribution directions. Local ratios and any actual
-- amounts due under HSC §§33670 and 33675 are supplied separately.
structure Allocation where
  compensateOn93aLevy : Nat
  useRTCfor93b : Bool
  hsc33675dFirst : Bool
  penaltyInterestUnder4653_6_4655_4_4658_4 : Bool
  deriving DecidableEq

def destinations (fiscalYear credit33670b credit33675d : Nat) : Allocation :=
  ⟨credit33670b+credit33675d, fiscalYear ≥ 1979, true, true⟩

theorem current_allocation (one two : Nat) :
    destinations 2025 one two = ⟨one+two,true,true,true⟩ := rfl
end TaxLaw.CountyCharge
