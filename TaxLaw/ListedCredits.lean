import TaxLaw.ListedTrace
import TaxLaw.EarnedCategories
import TaxLaw.ChildTerritory
import TaxLaw.CreditLimit
namespace TaxLaw.Lists
open Lean
open TaxCode.Individual
open FilingCredit

theorem earned_limit (cp pp eia thr e agi : Int) :
    let maximum := cp*eia
    let taper := pp*D.pos (max agi e-thr)
    let limit := max (maximum-taper) 0
    read (.quantity .excessIfAny) [2,3] ⟨some true,.amounts 10000 [(2,maximum),(3,taper)]⟩ =
      .resolved (.amount ⟨limit,10000⟩) ∧
    D.eicScaled cp pp eia thr e agi = min (D.pos (cp*min e eia)) limit := by
  constructor
  · simp [read,select,amount,Operator.arityOk,Values.positions]
  · simp only [D.eicScaled,D.pos]; omega

def withoutChild (g : Gate) : Evidence :=
  ⟨some true,.checks [(12,some g.requiredPrincipalAbodeTest),(13,some g.filerOrJointSpouseAgeTest),
                      (14,some (!g.claimableDependent))]⟩

theorem no_qualifying_child (g : Gate) (h : g.qcBeforeIdentification = 0) :
    read (.logic .allOf) [12,13,14] (withoutChild g) =
      .resolved (.test (.condition (basicEligible g))) := by
  simp only [withoutChild,basicEligible,h]
  cases g.requiredPrincipalAbodeTest <;> cases g.filerOrJointSpouseAgeTest <;>
    cases g.claimableDependent <;> decide +kernel

def aggregate (profit : Bool) (activities : List Int) :=
  (activities.map fun n => if profit then max 0 n else max 0 (-n)).sum

theorem passive_ledger (xs : List Int) : aggregate true xs - aggregate false xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [aggregate,List.map_cons,List.sum_cons,Bool.false_eq_true,↓reduceIte] at *
    omega

theorem disqualification (x : InvestmentIncome) :
    let costs := x.directlyAllocatedExpensesExInterest+x.properlyAllocatedInterest
    let rents := x.nontradeRentsRoyalties-costs
    let passive := x.disjointPassive469.sum.toNat
    read (.quantity .sum) [59,60] (pair 59 60 x.directlyAllocatedExpensesExInterest x.properlyAllocatedInterest)
      = .resolved (.amount ⟨costs,1⟩) ∧
    read (.quantity .excessIfAny) [57,58] (pair 57 58 x.nontradeRentsRoyalties costs)
      = .resolved (.amount ⟨rents,1⟩) ∧
    read (.quantity .excessIfAny) [63,64]
        (pair 63 64 (aggregate true x.disjointPassive469) (aggregate false x.disjointPassive469))
      = .resolved (.amount ⟨passive,1⟩) ∧
    netOther x = rents+passive := by
  refine ⟨add_pair ..,?_,?_,rfl⟩
  · rw [fixed_excess]; congr 3; omega
  · rw [fixed_excess,passive_ledger]

-- The printed $3,000 in (d) is replaced by $2,500 under (h).
-- This step computes the potential increase, not the allowed
-- refundable credit. Form 8812 then checks its other ceilings.
def payMethod (q : FilingCredit.Calculation) := D.pctRound (D.pos (q.earned8812-2500)) 1500
def otherMethod (q : FilingCredit.Calculation) := D.pos (roundDollar (socialTwice q.taxes) 2-q.eitcAllowed)

theorem child_refund (q : FilingCredit.Calculation) (territory : Bool)
    (permitted : territory || (q.kidsCounted8812 : Int) ≥ 3) :
    let additional := max (payMethod q) (otherMethod q)
    let lines := childLines q territory
    read (.quantity .excessIfAny) [15,16] (pair 15 16 (roundDollar (socialTwice q.taxes) 2) q.eitcAllowed) =
      .resolved (.amount ⟨otherMethod q,1⟩) ∧
    read (.quantity .greater) [13,14] (pair 13 14 (payMethod q) (otherMethod q)) =
      .resolved (.amount ⟨additional,1⟩) ∧
    lines.refundableUnderCombinedUnusedCap = if q.elects911 then 0 else
      min (1700*(q.kidsCounted8812:Int)) (min additional (lines.afterPhaseout-lines.nonrefundable)) := by
  refine ⟨?_,?_,?_⟩
  · rw [fixed_excess]; simp [otherMethod,D.pos]; omega
  · simp [read,pair,select,amount,Operator.arityOk,Values.positions]
  · simp only [childLines,permitted,ite_true]; rfl

theorem legacy_advance (x : Advance) :
    read (.quantity .product) [64,65] (pair 64 65 2000 (x.childrenForAdvances-x.childrenForCredit:Nat)) =
      .resolved (.amount ⟨(FilingCredit.reconcile x).maximumProtection,1⟩) := by
  simp [read,select,amount,pair,Values.positions,Operator.arityOk,FilingCredit.reconcile]

open PersonalCredit
theorem certificate_rate (x : Certificate) :
    let points := x.rateBps*x.interestOnRemainingCertifiedAmount
    let cap := 2000*x.shareInHomeBps
    read (.quantity .product) [1,2] (pair 1 2 x.rateBps x.interestOnRemainingCertifiedAmount)
      = .resolved (.amount ⟨points,1⟩) ∧
    certifiedInterest x =
      ((if x.rateBps ≤ 2000 then points else min cap points)+5000)/10000 := by
  constructor
  · simp [read,pair,select,amount,Operator.arityOk,Values.positions]
  · simp only [certifiedInterest]; split <;> split <;> omega
end TaxLaw.Lists
