import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive FranchiseDebtOrigin where
  | insurance7_5 | personalIncomeTax | otherPart10Amount | corporation11 | coverage32 | procedure10_2 | restitution19722
  | excessPremiumSubsidy | vehicles10878 | referredCourt19280 | reciprocal19291 | part10_8 | other
  deriving Repr, DecidableEq, ToJson, FromJson
def franchiseRank : FranchiseDebtOrigin → Nat
  | .other => 0 | .vehicles10878 => 2 | .referredCourt19280 => 3 | .reciprocal19291 => 4 | .part10_8 => 5
  | _ => 1
structure PriorityDebt where
  category : FranchiseDebtOrigin
  dueCents : Nat
  deriving Repr, ToJson, FromJson
structure FranchiseCollection where
  received : Date
  dueFromSameDebtor : List PriorityDebt
  amountCents : Nat
  voluntary : Bool
  -- Zero-based designation within this debtor's list.
  designatedIndex : Option Nat
  deriving Repr, ToJson, FromJson
def amountAtRank (q : FranchiseCollection) (rank : Nat) :=
  (q.dueFromSameDebtor.map (fun d => if franchiseRank d.category == rank then d.dueCents else 0)).sum
def priorityBuckets (q : FranchiseCollection) :=
  [1,2,3,4,5].map (amountAtRank q)
def allocateBuckets (paid : Nat) : List Nat → List Nat
  | [] => []
  | debt :: more => min paid debt :: allocateBuckets (paid-debt) more
theorem priority_total (debts : List Nat) (amount : Nat) :
    (allocateBuckets amount debts).sum = min amount debts.sum := by
  induction debts generalizing amount with
  | nil => simp [allocateBuckets]
  | cons a rest ih => simp only [allocateBuckets,List.sum_cons,ih]; omega
def priorityApplicable (q : FranchiseCollection) := q.received.valid && q.received.stamp ≥ 20260629
def designatedDebt (q : FranchiseCollection) := q.designatedIndex.bind (fun i => q.dueFromSameDebtor[i]?)
def acceptedDesignation (q : FranchiseCollection) :=
  priorityApplicable q && q.voluntary && (designatedDebt q).any (fun d =>
    d.category == .personalIncomeTax || d.category == .restitution19722)
def badDesignation (q : FranchiseCollection) :=
  q.voluntary && q.designatedIndex.isSome && (designatedDebt q).isNone
def applyPriority (q : FranchiseCollection) :=
  priorityApplicable q && !acceptedDesignation q && !badDesignation q && amountAtRank q 0 == 0 &&
    (q.dueFromSameDebtor.filter (·.dueCents > 0)).length > 1 && q.amountCents < (priorityBuckets q).sum
def collectionPriorityRows (src : String) (q : FranchiseCollection) : Plan Effect :=
  let assigned := acceptedDesignation q
  let ok := applyPriority q
  let debt := (designatedDebt q).map (·.dueCents)
  let applied := min q.amountCents (debt.getD 0)
  let ranked := allocateBuckets q.amountCents (priorityBuckets q)
  let bucket := fun (i : Nat) (msg : String) => directRow ok msg ++
    [clause ok False (Effect.cents (ranked[i]?.getD 0))]
  ⟨src,[
    directRow ok "Apply by rank to this debtor's insufficient payment. Resolve any priority within a rank separately." ++
      [clause (!priorityApplicable q) False (.review "Check the version before June 29, 2026, or validate the receipt date."),
       clause (priorityApplicable q && !assigned && (amountAtRank q 0 > 0 || badDesignation q)) False
         (.review "Verify each debt's statutory class and the designated index.")],
    bucket 0 "First, Parts 7.5, 10, 10.2, 11 and 32, section 19722 and excess advance premium subsidies.",
    bucket 1 "Second, section 10878 delinquencies.",
    bucket 2 "Third, section 19280 article referrals.",
    bucket 3 "Fourth, section 19291 article referrals.",
    bucket 4 "Fifth, Part 10.8 taxes.",
    directRow assigned "Apply this voluntary personal income tax or section 19722 payment as designated." ++
      [clause assigned False (.cents applied),
       clause (assigned && q.amountCents > applied) False
         (.review "Check whether excess is an advance or overpayment on the designated liability.")]]⟩
def priorityCollectionCase : FranchiseCollection :=
  ⟨⟨2026,6,29⟩,[⟨.part10_8,7000⟩,⟨.vehicles10878,3000⟩,⟨.personalIncomeTax,12000⟩,
   ⟨.referredCourt19280,2500⟩,⟨.restitution19722,5000⟩],21300,false,some 4⟩
theorem order_and_designation :
    let p := priorityCollectionCase
    applyPriority p ∧ allocateBuckets p.amountCents (priorityBuckets p) = [17000,3000,1300,0,0] ∧
    !applyPriority {p with voluntary := true} ∧ acceptedDesignation {p with voluntary := true} ∧
    applyPriority {p with voluntary := true, designatedIndex := some 0} ∧
    !applyPriority {p with received := ⟨2026,6,28⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw
