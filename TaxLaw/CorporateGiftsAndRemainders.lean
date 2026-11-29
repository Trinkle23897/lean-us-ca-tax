import TaxLaw.ProtectionOfDonatedLand
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
deriving instance Repr,ToJson,FromJson for Partial,Liability

def Eligible24359 : Organization → Prop
  | .government p => p
  | .charity dom charity noInure canLobby noCampaign trust inside =>
       dom ∧ charity ∧ noInure ∧ canLobby ∧ noCampaign ∧ (trust → inside)
  | .warVeterans d n | .burial d n => d ∧ n
  | _ => False

theorem local_recipient (x : Organization) (v : Bool) :
    some (donee true true x)=some v ↔ (v=true ↔ Eligible24359 x) := by
  cases x <;> cases v <;> simp [donee,Eligible24359] <;> grind

structure GiftPeriod where
  payment : California.Date
  accrual : Bool
  boardAuthorized2025 : Bool
  electedAtFiling : Bool
  futureTangibleOrSeverableFixture : Bool
  interveningRightsExpired : Bool
  allHeldByUnrelated : Bool
  deriving Repr,ToJson,FromJson

def withinGivingYear (g : GiftPeriod) : Option Bool :=
  if g.payment.valid then
    some (paid2025 g.payment.stamp g.accrual g.boardAuthorized2025 g.electedAtFiling &&
       futurePossession g.futureTangibleOrSeverableFixture g.interveningRightsExpired g.allHeldByUnrelated)
  else none

theorem when_paid_by_company (g : GiftPeriod) (v : Bool) :
    withinGivingYear g=some v ↔ g.payment.valid ∧
      (v=true ↔
       (20250101 ≤ g.payment.stamp ∧ g.payment.stamp ≤ 20251231 ∨
         20260101 ≤ g.payment.stamp ∧ g.payment.stamp ≤ 20260415 ∧
         g.boardAuthorized2025 ∧ g.electedAtFiling ∧ g.accrual) ∧
       (g.futureTangibleOrSeverableFixture → g.interveningRightsExpired ∨ g.allHeldByUnrelated)) := by
  cases v <;> simp [withinGivingYear,paid2025,futurePossession] <;> grind

theorem limited_partial_transfer (g : Partial) (v : Nat) :
    some (partialAmount g)=some v ↔
      Rules.Clauses (¬g.whole) (g.residenceOrFarmRemainder ∨ g.undividedPortion ∨ g.qualifiedConservation)
        g.valueOfGift (min g.valueOfGift g.wouldAllowInTrust) g.valueOfGift v := by
  simp [partialAmount,exceptionalPart,Rules.Clauses];grind

structure TermInterest where
  value : Nat
  straightLineDepreciation : Nat
  depletion : Nat
  years : Nat
  prescribedBps : Option Nat
  deriving Repr,ToJson,FromJson

def discountedTerm (x : TermInterest) :=
  termValue (x.value-x.straightLineDepreciation-x.depletion) x.years x.prescribedBps

theorem discounted_at_prescribed_rate (x : TermInterest) (v : Nat × Nat) :
    some (discountedTerm x)=some v ↔
      v.1 = (x.value-(x.straightLineDepreciation+x.depletion))*10000^x.years ∧
      (x.prescribedBps=none → v.2=10600^x.years) ∧
      ∀ b, x.prescribedBps=some b → v.2=(10000+b)^x.years := by
  obtain ⟨n,d⟩ := v
  cases h : x.prescribedBps <;> simp [discountedTerm,termValue,h,Nat.sub_sub,eq_comm]

theorem no_twice_deducted_interest (g : Liability) (v : Nat) :
    some (reduceDebt g)=some v ↔
      (¬g.assumedOrSubject → v=g.beforeAntiDuplication) ∧
      (g.assumedOrSubject → v=g.beforeAntiDuplication-
        (g.interestAfterGift+min g.bondFinancingBefore g.bondInterestBeforeNotTaxable)) := by
  simp [reduceDebt,Nat.sub_sub];grind

def foreignFoundation (x : Bool × Nat) := if x.1 then 0 else x.2

theorem barred_under_4948 (x : Bool × Nat) (v : Nat) :
    some (foreignFoundation x)=some v ↔
      (x.1 → v=0) ∧ (¬x.1 → v=x.2) := by simp [foreignFoundation];grind

structure Advocacy where
  personalOutlayOnBehalfOfEligibleOrganization : Bool
  influencesLegislation : Bool
  specifiedChurch : Bool
  directBusinessInterest : Bool
  evading162ePrincipalGoal : Bool
  deriving Repr,ToJson,FromJson

def disallowedAdvocacy (x : Advocacy) := lobby x.personalOutlayOnBehalfOfEligibleOrganization
  x.specifiedChurch x.influencesLegislation x.directBusinessInterest x.evading162ePrincipalGoal

theorem separate_lobbying_tests (x : Advocacy) (v : Bool × Bool) :
    some (disallowedAdvocacy x)=some v ↔
     (v.1=true ↔ x.personalOutlayOnBehalfOfEligibleOrganization ∧ x.influencesLegislation ∧ ¬x.specifiedChurch) ∧
     (v.2=true ↔ x.directBusinessInterest ∧ x.evading162ePrincipalGoal) := by
  rcases v with ⟨a,b⟩
  simp [disallowedAdvocacy,lobby];grind

def boardPayment (day : Nat) : GiftPeriod := ⟨⟨2026,4,day⟩,true,true,true,false,false,false⟩
end TaxLaw.AnnualTaxLaw
