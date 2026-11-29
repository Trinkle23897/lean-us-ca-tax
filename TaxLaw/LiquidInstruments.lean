import TaxLaw.ContributedOrDistributed
namespace TaxLaw.PropertyPartnerLaw
open Lean
open California (Date)

/-- Test direct limbs first. Entity interests here do not already
    qualify under another limb. Values use 1.731-2(c)(4). -/
inductive Test where
 | financial (traded readilyConvertible substantiallyLinked : Bool)
 | currency (traded : Bool)
 | commonTrustFund | ric (offeredOrOutstandingRedeemables : Bool)
 | metal (traded activeUse regulationExcludes : Bool)
 | entity (cashAndMarketable allAssets valueAttributable : Nat)
 | other
 deriving Repr,FromJson,ToJson

def marketPart (v : Nat) : Test → Option Nat
 | .financial a b c => some (if a || b || c then v else 0)
 | .currency a | .ric a => some (if a then v else 0)
 | .commonTrustFund => some v
 | .metal a b c => some (if a && !b && !c then v else 0)
 | .entity m t s =>
    if t=0 ∨ m>t ∨ s>v then none
    else some (if 10*m≥9*t then v else if 5*m≥t then s else 0)
 | .other => some 0

def liquid (p : Nat × Test) := marketPart p.1 p.2
def LiquidLaw (v : Nat) (s : Test) (y : Nat) : Prop :=
 y ≤ v ∧ match s with
 | .financial a b c => y = if a ∨ b ∨ c then v else 0
 | .currency a | .ric a => y = if a then v else 0
 | .commonTrustFund => y = v
 | .metal a b c => y = if a ∧ ¬b ∧ ¬c then v else 0
 | .entity m t d =>
   0<t ∧ m≤t ∧ d≤v ∧
    (10*m≥9*t → y=v) ∧ (5*m≥t ∧ 10*m<9*t → y=d) ∧ (5*m<t → y=0)
 | .other => y=0
theorem entity_bands (p : Nat × Test) (v : Nat) :
 liquid p=some v ↔ LiquidLaw p.1 p.2 v := by
 rcases p with ⟨_,t⟩
 cases t <;> simp [liquid,marketPart,LiquidLaw] <;> grind

structure Tier where
 activeSubstantialManagement : Bool
 capitalNumerator : Nat
 profitsNumerator : Nat
 whole : Nat
 deriving Repr,FromJson,ToJson
def traceTier (t : Tier) :=
 if t.whole>0 ∧ max t.capitalNumerator t.profitsNumerator≤t.whole then
    some (t.activeSubstantialManagement || 5*max t.capitalNumerator t.profitsNumerator≥t.whole)
 else none

theorem under_one_fifth (t : Tier) (v : Bool) :
 traceTier t=some v ↔ t.whole>0 ∧ t.capitalNumerator≤t.whole ∧ t.profitsNumerator≤t.whole ∧
    (v=false ↔ ¬t.activeSubstantialManagement ∧ 5*t.capitalNumerator<t.whole ∧ 5*t.profitsNumerator<t.whole) := by
 cases v <;> simp [traceTier] <;> grind

/-- Assess the investment-firm test after regulatory exceptions,
    attribution and entire ownership history, including transfers. -/
structure FundFacts where
 neverOtherTrade : Bool
 alwaysSubstantiallyListedAssets : Bool
 onlyEligibleContributions : Bool
 linkedNonrecognitionWithIneligibleTransferor : Bool
 deriving Repr,FromJson,ToJson
def allExempt (x : FundFacts) := x.neverOtherTrade && x.alwaysSubstantiallyListedAssets &&
    x.onlyEligibleContributions && !x.linkedNonrecognitionWithIneligibleTransferor

structure Security where
 currentFMV : Nat
 own : Bool
 acquired : Date
 firstMarketable : Date
 distributed : Date
 acquiredNonrecognition : Bool
 exchangedLiquid : Nat
 exchangedTotal : Nat
 issuerHadNoOutstandingLiquid : Bool
 disqualifyingLaterInfusions : Nat
 investment : FundFacts
 /-- This route concerns an entirely marketable, non-successor
     security after anti-abuse review. Partial look-through is separate. -/
 natureAndExceptionsConfirmed : Bool
 deriving Repr,FromJson,ToJson

def limitDay (s : Security) :=
 ISO.afterMonths (if s.acquired.stamp>s.firstMarketable.stamp then s.acquired else s.firstMarketable) 60
def known (s : Security) :=
 s.natureAndExceptionsConfirmed && s.acquired.valid && s.firstMarketable.valid && s.distributed.valid &&
 (ISO.afterMonths s.acquired 6).valid && (limitDay s).valid &&
 s.acquired.stamp ≤ s.distributed.stamp && s.firstMarketable.stamp ≤ s.distributed.stamp &&
 s.disqualifyingLaterInfusions ≤ s.currentFMV && s.exchangedLiquid ≤ s.exchangedTotal &&
 (!s.acquiredNonrecognition || s.exchangedTotal>0)

def exceptAcquisition (s : Security) :=
 s.own || (s.distributed.stamp≤(limitDay s).stamp &&
    ((s.acquiredNonrecognition && 5*s.exchangedLiquid<s.exchangedTotal) ||
     (s.issuerHadNoOutstandingLiquid && (ISO.afterMonths s.acquired 6).stamp≤s.firstMarketable.stamp)))

def afterExceptions (s : Security) :=
 if !known s then none
 else if allExempt s.investment then some 0
 else if exceptAcquisition s then
     some (if 5*s.disqualifyingLaterInfusions<s.currentFMV then 0 else s.disqualifyingLaterInfusions)
 else some s.currentFMV

theorem exempt_part (q : Security) (v : Nat) :
 afterExceptions q=some v ↔ known q ∧ v≤q.currentFMV ∧
    (allExempt q.investment → v=0) ∧
    (¬allExempt q.investment → (¬exceptAcquisition q → v=q.currentFMV) ∧
      (exceptAcquisition q → (5*q.disqualifyingLaterInfusions<q.currentFMV → v=0) ∧
       (5*q.disqualifyingLaterInfusions≥q.currentFMV → v=q.disqualifyingLaterInfusions))) := by
 have h:known q→q.disqualifyingLaterInfusions≤q.currentFMV := by simp [known];grind
 simp only [afterExceptions];grind

def monthsHeld (day : Nat) : Security :=
 ⟨1000,false,⟨2020,1,14⟩,⟨2020,7,day⟩,⟨2025,7,12⟩,false,0,0,true,0,⟨false,true,true,false⟩,true⟩
end TaxLaw.PropertyPartnerLaw
