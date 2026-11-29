import TaxLaw.GrossPostings
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions Personal
structure FeeBook where
  initial : Input
  cases : List CaseItem
  interestOutsideAward : Nat
  allocationsW2NonInvestmentFeesAndClaimsChecked : Bool
  deriving Repr,ToJson,FromJson

structure ClaimBase where
  beforeFees : Nat
  excludedUnder104and111 : Nat
  wagesPostedBefore : Nat
  aboveLine : Nat
  miscBeforeFloor : Nat
  increment : Int
  deriving Repr,DecidableEq,ToJson

def costsByClaim (ca : Bool) (xs : List CaseItem) : ClaimBase :=
  ⟨(xs.map (includedAward ca)).sum,((xs.flatMap CaseItem.judgments).map (freeDamage ca)).sum,
   (xs.map CaseItem.reportedWagesInThisAward).sum,(xs.map (feePortion ca)).sum,
   if ca then (xs.map miscRemaining).sum else 0,(xs.map (additions ca)).sum⟩

theorem amounts_carried_once (ca : Bool) (xs : List CaseItem) :
    let y := costsByClaim ca xs
    y.increment+y.wagesPostedBefore+y.aboveLine = y.beforeFees := by
  simp only [costsByClaim]
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    have a : additions ca q = (includedAward ca q:Int)-feePortion ca q-q.reportedWagesInThisAward := rfl
    omega

structure CalculatedClaims where
  federal : ClaimBase
  state : ClaimBase
  stateMiscAfterFloor : Int
  jointTax : Personal.Output
  deriving Repr,ToJson

def verifiableInput (p : Input) :=
  p.child.isNone && !has2555 p && p.investment.isNone &&
  p.base.california.residence.source?.isNone && p.base.household.otherIncome == 0 &&
  p.base.california.adjustments.otherAdditions == 0 && p.base.california.adjustments.otherSubtractions == 0
def permissible (x : FeeBook) :=
  verifiableInput x.initial && x.allocationsW2NonInvestmentFeesAndClaimsChecked &&
    x.cases.all checkedCase && (x.cases.map CaseItem.lineKey).Nodup &&
    (x.cases.map CaseItem.reportedWagesInThisAward).sum ≤ x.initial.base.household.wages.toNat
def afterFloor (y : Input) (t : Output) :=
  California.pos (y.base.california.items.miscSubjectToFloor-California.percent (California.pos t.federal.line.agi) 2)
def litigant (x : FeeBook) : Except String CalculatedClaims := do
  if !permissible x then
    throw "Verify origin, W-2 amounts, unique claims, allocated fees and taxable interest for a California resident."
  let u := costsByClaim false x.cases
  let s := costsByClaim true x.cases
  let y := post x.initial u.increment s.increment x.interestOutsideAward s.miscBeforeFloor
  let t ← Personal.calculate y
  return ⟨u,s,afterFloor y t,t⟩
theorem assessed_claims (x : FeeBook) (r : CalculatedClaims) (ok : litigant x = .ok r) :
    (x.cases.map CaseItem.lineKey).Nodup ∧ r.federal.miscBeforeFloor = 0 ∧
    r.state.increment+r.state.wagesPostedBefore+r.state.aboveLine = r.state.beforeFees := by
  simp only [litigant] at ok
  split at ok <;> try contradiction
  simp only [Bind.bind,Except.bind] at ok
  split at ok <;> try contradiction
  rw [←Except.ok.inj ok]
  refine ⟨?_, rfl, amounts_carried_once true x.cases⟩
  unfold permissible at *; grind

def oneAward (retaliation : Bool) (legalFees : Nat) : FeeBook :=
  let basis := if retaliation then Action.discrimination .federalWhistleblowerProtection else .irs7623b
  ⟨{Cases.baseline with base := {Cases.baseline.base with household := California.Examples.worker}},
   [⟨1,basis,80000,[],0,legalFees,legalFees,legalFees,true⟩],0,true⟩

def physicalClaim (p : Bool) : FeeBook :=
  let amount : Damaged := ⟨20000,⟨p,true,2200,false,false,false,false⟩,2000,1500,2000,1000⟩
  let penalty : Damaged := ⟨5000,⟨true,false,0,true,false,false,false⟩,0,0,0,0⟩
  let both : CaseItem := ⟨1,.discrimination .civil703or704or717,0,[amount,penalty],4000,
                             3300,1800,2100,false⟩
  {oneAward true 8000 with cases := [both],interestOutsideAward := 1900}
end TaxLaw.OrdinaryBase
