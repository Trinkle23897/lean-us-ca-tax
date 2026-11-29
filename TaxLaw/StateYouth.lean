import TaxLaw.StateEarnedRows
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual California PersonalCredit
-- Nominal §17052.1(a), §17052.2(a). Graduated reductions are
-- set by FTB as of 2024. Base thresholds adjust *after* the
-- specified minimum wage year, not at the start of that year.
inductive ReductionBasis where
  | original20 | adjustedToCent | reuse2022 | setGraduatedRate
  deriving DecidableEq, Repr, ToJson

def reductionRule (y reached15 : Nat) : ReductionBasis :=
  if y ≥ 2024 then .setGraduatedRate
  else if y == 2022 then .adjustedToCent
  else if y > reached15 then .reuse2022
  else .original20

def youthThreshold (y reached15 prior : Nat) (june : Int) :=
  if y > reached15 then Definitions.indexCA prior june else 25000

theorem graduated_start (w : Nat) :
    reductionRule 2022 w = .adjustedToCent ∧ reductionRule 2025 w = .setGraduatedRate ∧
      youthThreshold w w 25000 300 = 25000 ∧ youthThreshold (w+1) w 25000 300 = 25750 := by
  simp [reductionRule,youthThreshold,Definitions.indexCA]

-- When earned is positive, the *actual* §17052 credit is a
-- prerequisite. A separate exception for YCTC is available only
-- after all non-earnings EITC requirements have been established.
def zeroEarnings (c : EarnedClaim) :=
  c.earned ≤ 0 && c.compensation ≤ 35640 && c.netLossBeforeLimits ≤ 35640

theorem both_thresholds (c : EarnedClaim) :
    zeroEarnings c = true ↔ c.earned ≤ 0 ∧ c.compensation ≤ 35640 ∧ c.netLossBeforeLimits ≤ 35640 := by
  simp [zeroEarnings,and_assoc]

theorem above_last_row (x : Int) (k : Nat) (h : 32900 < x) :
    earnedTable x k = 0 ∧ youthCredit x k = 0 := by
  rw [←ftb_amounts]
  simp [compressed,show ¬x ≤ 32900 by omega,youthCredit,h]

theorem fixed_under_six (h : Household) (a : Int) (c : EarnedClaim) (k n : Nat)
    (many : 0 < k) (also : 0 < n) (zero : zeroEarnings c) :
    (refundables h a {c with qualifyingChildren := k} 10000).young =
      (refundables h a {c with qualifyingChildren := n} 10000).young := by
  unfold zeroEarnings at zero
  simp [refundables,show k ≠ 0 by omega,show n ≠ 0 by omega,many,also,zero]
  split <;> rfl

theorem young_requires_child (h : Household) (a p : Int) (c : EarnedClaim)
    (absent : c.childUnderSix = false ∨ c.qualifyingChildren = 0) :
    (refundables h a c p).young = 0 := by
  unfold refundables; rcases absent with e|e <;> simp [e] <;> split <;> rfl

theorem zero_earnings_only_young (h : Household) (a : Int) (c : EarnedClaim)
    (days : 183 ≤ c.daysInCalifornia) (invest : c.investments ≤ 4814) (agi : a ≤ 32900)
    (child : c.childUnderSix) (kids : 0 < c.qualifyingChildren) (zero : c.earned ≤ 0) :
    (refundables h a c 10000).foster = 0 ∧
      (refundables h a c 10000).young = (if zeroEarnings c then 1189 else 0) := by
  have empty : earnedTable c.earned c.qualifyingChildren = 0 := by
    rw [←ftb_amounts]; simp [compressed, show ¬1 ≤ c.earned by omega]
  have enough : calEITC c.earned a c.qualifyingChildren ≤ 0 := by
    simp only [calEITC,empty]; grind
  have unit : portion (youthCredit c.earned 1) 10000 = 1189 := by
    simp [portion,youthCredit,nearest,pos,show ¬c.earned > 32900 by omega,
      show max 0 (c.earned - 27425) = 0 by omega]
    decide
  simp [refundables,show ¬c.daysInCalifornia < 183 by omega,show ¬4814 < c.investments by omega,
    show ¬32900 < a by omega,child,kids,show c.qualifyingChildren ≠ 0 by omega,zeroEarnings,
    show ¬0 < calEITC c.earned a c.qualifyingChildren by omega,unit]

inductive Agency where
  | countyWelfareOrProbation (administersIVE : Bool)
  | tribeOrganizationOrConsortium (inOrLandsInCA agreement105531 : Bool)
  | other
  deriving DecidableEq, ToJson, FromJson, Repr

def validAgency : Agency → Bool
  | .countyWelfareOrProbation yes => yes
  | .tribeOrganizationOrConsortium lands agreement => lands && agreement
  | .other => false

inductive Placement where | afdcFCIncludingTribal11402 | approvedRelative11450 | other
  deriving DecidableEq, ToJson, FromJson, Repr

structure PlacementProof where
  agency : Agency
  place : Placement
  ageWhileInPlacement : Nat
  voluntaryAgreement : Bool
  juvenileCourtOrder : Bool
  deriving ToJson, FromJson, Repr

def placement (p : PlacementProof) : FosterFacts :=
  ⟨p.ageWhileInPlacement,p.place != .other, validAgency p.agency,p.voluntaryAgreement || p.juvenileCourtOrder⟩

theorem titleIVE_and_age (p : PlacementProof) (age : Nat) :
    fosterUnit (historyOK (placement p)) age = 1 ↔
      p.ageWhileInPlacement ≥ 13 ∧ p.place ≠ .other ∧ validAgency p.agency ∧
        (p.voluntaryAgreement ∨ p.juvenileCourtOrder) ∧ 18 ≤ age ∧ age ≤ 25 := by
  simp [placement,historyOK,fosterUnit,and_assoc]; omega

theorem tribal_agreement (inState pact : Bool) :
    validAgency (.tribeOrganizationOrConsortium inState pact) = true ↔ inState ∧ pact := by simp [validAgency]
end TaxLaw.FilingCredit
