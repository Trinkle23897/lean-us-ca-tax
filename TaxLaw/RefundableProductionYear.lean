import TaxLaw.ProductionSalesElection
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (RefundEdition Stream payments)

/-- 17053.98.1(k) and 23698.1(k), SB 186 text. This selector requires
    the legal edition independently. The 2025 return path uses the
    contemporaneous FTB instruction edition and never selects by date alone. -/
structure RefundVote where
  shareAssignedOrDistributed : Nat
  firstYearNetLiability : Nat
  certificateYear : Nat
  timelyOriginalElectionYear : Option Nat
  purchasedIndependent : Bool
  noOtherElectionAndLimitAllowsInFull : Bool
  deriving Repr,ToJson,FromJson

def voteOK (p : RefundVote) :=
   p.certificateYear≥2025 && p.timelyOriginalElectionYear==some p.certificateYear &&
   !p.purchasedIndependent && p.noOtherElectionAndLimitAllowsInFull &&
     p.shareAssignedOrDistributed>p.firstYearNetLiability

def productionRefund (p : RefundVote) : Option Stream :=
   if voteOK p then some (payments .statutes2026 (p.shareAssignedOrDistributed-p.firstYearNetLiability)) else none

theorem ninety_five (p : RefundVote) (v : Stream) :
    productionRefund p=some v ↔
     p.certificateYear≥2025 ∧ p.timelyOriginalElectionYear=some p.certificateYear ∧
     ¬p.purchasedIndependent ∧ p.noOtherElectionAndLimitAllowsInFull ∧
     p.firstYearNetLiability<p.shareAssignedOrDistributed ∧ v.years=2 ∧
     v.aggregateCents=95*(p.shareAssignedOrDistributed-p.firstYearNetLiability) ∧
     v.forfeitedCents+v.aggregateCents=100*(p.shareAssignedOrDistributed-p.firstYearNetLiability) ∧
     v.aggregateCents≤2*v.annualCents ∧ 2*v.annualCents≤v.aggregateCents+1 := by
   cases v; simp [productionRefund,voteOK,payments];grind

structure TwoPayments where
  election : RefundVote
  nextNetCents : Nat
  arrearsFirstCents : Nat
  arrearsNextCents : Nat
  deriving Repr,ToJson,FromJson

structure Distribution2 where
  firstNetUsed : Nat
  firstOtherDue : Nat
  firstCheck : Nat
  secondNetUsed : Nat
  secondOtherDue : Nat
  secondCheck : Nat
  surrendered : Nat
  finalRoundingCent : Nat
  deriving DecidableEq,Repr,ToJson

/-- Half-up cent for year one. Under (k)(4)(A), year two is limited
    to the statutory remainder. Report the cent difference separately. -/
def applyPlan (x : TwoPayments) (s : Stream) : Distribution2 :=
   let one := s.annualCents
   let two := s.aggregateCents-one
   let cash := two-x.nextNetCents
   ⟨100*x.election.firstYearNetLiability,min one x.arrearsFirstCents,one-x.arrearsFirstCents,
    min two x.nextNetCents,min cash x.arrearsNextCents,cash-x.arrearsNextCents,s.forfeitedCents,one-two⟩

def payTwo (x : TwoPayments) := (productionRefund x.election).map (applyPlan x)

def Exhausted (x : TwoPayments) (s : Stream) (v : Distribution2) :=
   let two := s.aggregateCents-s.annualCents
   v.firstNetUsed=100*x.election.firstYearNetLiability ∧
   v.firstOtherDue=min s.annualCents x.arrearsFirstCents ∧
   v.firstOtherDue+v.firstCheck=s.annualCents ∧
   v.secondNetUsed=min x.nextNetCents two ∧
   v.secondOtherDue=min (two-v.secondNetUsed) x.arrearsNextCents ∧
   v.secondNetUsed+v.secondOtherDue+v.secondCheck=two ∧
   v.surrendered=s.forfeitedCents ∧ v.finalRoundingCent=s.annualCents-two

theorem apply_exactly_two (x : TwoPayments) (v : Distribution2) :
    payTwo x=some v ↔ ∃ s, productionRefund x.election=some s ∧ Exhausted x s v := by
   simp only [payTwo,Option.map_eq_some_iff]
   have eq (s : Stream) : applyPlan x s=v ↔ Exhausted x s v := by
     cases v; simp [applyPlan,Exhausted];omega
   simp only [eq]

theorem no_third_year (x : TwoPayments) (v : Distribution2) (h : payTwo x=some v) :
   v.firstNetUsed+v.firstOtherDue+v.firstCheck+v.secondNetUsed+v.secondOtherDue+v.secondCheck+
      v.surrendered=100*x.election.shareAssignedOrDistributed ∧ v.finalRoundingCent≤1 := by
  obtain ⟨s,p,h⟩ := (apply_exactly_two x v).mp h
  have c := (ninety_five x.election s).mp p
  unfold Exhausted at h
  omega

def voteExample (extra : Nat) : TwoPayments :=
   ⟨⟨21100+extra,21100,2027,some 2027,false,true⟩,90000,12000,8000⟩
end TaxLaw.StateCreditLaw
