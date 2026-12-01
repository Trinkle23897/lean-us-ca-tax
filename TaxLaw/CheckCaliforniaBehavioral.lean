import TaxLaw.StatutoryCheck
import California.Rates

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- One 2025 Part 10 tax unit. A joint return supplies the joint amount.
    A nonresident supplies CA income, not the worldwide rate denominator.
    The group case concerns one electing individual across all their groups. -/
inductive HealthBase where
  | resident540 (taxableLine19 : Int)
  | nonresident540NR (californiaLine35 : Int)
  | trustOrEstate541 (line20a esbtLine20b : Int)
  | group540NR (californiaTaxableByGroup : List Nat)
  | qualifiedSettlementFund
  | corporationPart11
  deriving Repr, ToJson, FromJson

/-- The individual amount is additive. Administrative treatment under
    Part 10.2 does not import an ordinary bracket or a reduction. -/
structure HealthAssessment where
  addedCents : Int
  wholeDollarsOnReturn : Int
  sectionForPart10point2 : Nat
  credits17039 : Bool
  statusAndReindexing17041 : Bool
  jointSplit17045 : Bool
  deriving Repr, ToJson, DecidableEq

inductive HealthEffect where
  | surcharge (assessment : HealthAssessment)
  | groupRateInstead (additionalBasisPoints : Nat) (additionalCentsByGroup : List Nat)
  deriving Repr, ToJson, DecidableEq

def personalSurcharge (base : Int) : Outcome HealthEffect :=
  if base ≤ 1000000 then .outside
  else .ordinary (.surcharge
    ⟨base-1000000,California.behavioralHealth base,17041,false,false,false⟩)

def healthRun : HealthBase → Outcome HealthEffect
  | .resident540 x | .nonresident540NR x => personalSurcharge x
  | .trustOrEstate541 a b => personalSurcharge (a+b)
  | .group540NR amounts =>
    if amounts.sum ≤ 1000000 then .outside
    else .special (.groupRateInstead 100 amounts)
  | .qualifiedSettlementFund | .corporationPart11 => .outside

/-- One percent of each dollar of excess is one cent. The form amount
    rounds that liability to the nearest dollar with half rounded up. -/
def healthOn (base : Int) : Outcome HealthEffect → Prop
  | .outside => base ≤ 1000000
  | .ordinary (.surcharge a) =>
    1000000 < base ∧ 100*a.addedCents = (base-1000000)*100 ∧
    100*a.wholeDollarsOnReturn-50 ≤ a.addedCents ∧ a.addedCents < 100*a.wholeDollarsOnReturn+50 ∧
    a.sectionForPart10point2 = 17041 ∧ a.credits17039 = false ∧
    a.statusAndReindexing17041 = false ∧ a.jointSplit17045 = false
  | _ => False

def healthLaw (x : HealthBase) (y : Outcome HealthEffect) : Prop :=
  match x with
  | .resident540 n | .nonresident540NR n => healthOn n y
  | .trustOrEstate541 ordinary s => healthOn (ordinary+s) y
  | .group540NR amounts =>
    (amounts.sum ≤ 1000000 ∧ y = .outside) ∨
    (1000000 < amounts.sum ∧ y = .special (.groupRateInstead 100 amounts))
  | .qualifiedSettlementFund | .corporationPart11 => y = .outside

theorem personal_surcharge_agrees (n : Int) (y : Outcome HealthEffect) :
    personalSurcharge n = y ↔ healthOn n y := by
  cases y with
  | ordinary a =>
    cases a with
    | surcharge a =>
      cases a
      by_cases h : n ≤ 1000000 <;>
        simp [personalSurcharge,healthOn,h,California.behavioralHealth,California.pos] <;> grind
    | groupRateInstead b v => simp [personalSurcharge,healthOn]; split <;> simp
  | outside => simp [personalSurcharge,healthOn]
  | needs _ | special _ => simp [personalSurcharge,healthOn]; split <;> simp

theorem health_agrees (x : HealthBase) (y : Outcome HealthEffect) :
    healthRun x = y ↔ healthLaw x y := by
  cases x with
  | resident540 _ | nonresident540NR _ | trustOrEstate541 _ _ =>
    exact personal_surcharge_agrees _ y
  | group540NR ns => by_cases h : ns.sum ≤ 1000000 <;> simp [healthRun,healthLaw,h] <;> grind
  | qualifiedSettlementFund | corporationPart11 => exact eq_comm

def behavioral : Rule :=
  rule healthLaw healthRun health_agrees (.trustOrEstate541 800000 200050)

theorem individual_and_group :
    healthRun (.resident540 1000000) = .outside ∧
    healthRun (.nonresident540NR 1000049) =
      .ordinary (.surcharge ⟨49,0,17041,false,false,false⟩) ∧
    healthRun (.trustOrEstate541 800000 200050) =
      .ordinary (.surcharge ⟨50,1,17041,false,false,false⟩) ∧
    healthRun (.group540NR [800000,200050]) =
      .special (.groupRateInstead 100 [800000,200050]) ∧
    healthRun .qualifiedSettlementFund = .outside := by decide +kernel

end TaxLaw.CheckCalifornia
