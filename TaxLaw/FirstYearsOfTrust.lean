import TaxLaw.FederalTrustAccumulation
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Prior Allocated oldest)

def EarliestFirst : Nat → List Prior → List Allocated → Prop
  | _, [], [] => True
  | n, p::rest, a::more =>
    PerYear n p a ∧ EarliestFirst (n-a.amount) rest more
  | _, _, _ => False

theorem ordered_and_taxed_once (n : Nat) (x : List Prior) (rows : List Allocated) :
    oldest n x=rows ↔ EarliestFirst n x rows := by
  induction x generalizing n rows with
  | nil => cases rows <;> simp [oldest,EarliestFirst]
  | cons h t ih =>
    cases rows with
    | nil => simp [oldest,EarliestFirst]
    | cons a more =>
      simp only [oldest,List.cons.injEq, EarliestFirst, deemed_taxes_by_share,ih]
      by_cases k : PerYear n h a
      · have used : n-h.remainingUNI=n-a.amount := by have := k.2.1; omega
        simp only [used]
      · simp [k]

structure EarlyYears where
  amount : Nat
  eligibleOldestFirst : List Prior
  deriving Repr, ToJson, FromJson

def chronologicalHistory (ps : List Prior) :=
  ps.all (fun p => p.age > 0) && decide (ps.Pairwise (fun p q => p.age > q.age))

def applyYears (x : EarlyYears) :=
  if chronologicalHistory x.eligibleOldestFirst then
    some (oldest x.amount x.eligibleOldestFirst,false)
  else none

theorem first_in_first_out (x : EarlyYears) (v : List Allocated × Bool) :
    applyYears x=some v ↔ chronologicalHistory x.eligibleOldestFirst ∧
      EarliestFirst x.amount x.eligibleOldestFirst v.1 ∧
      (v.1.map Allocated.amount).sum=min x.amount (x.eligibleOldestFirst.map Prior.remainingUNI).sum ∧
      ¬v.2 := by
  have total := TrustIncome.allocated_in_full x.amount x.eligibleOldestFirst
  cases v
  simp [applyYears,←ordered_and_taxed_once];grind

/-- Inadequate records. Supply ages of years in which existence is
    established. The second component denies a retroactive refund. -/
def missingRecords (x : Nat × List Nat) : Option (Nat × Nat × Bool) :=
  let n := x.2.foldl max 0
  if n=0 then none else some (n,x.1,false)

theorem earliest_proved_existence (x : Nat × List Nat) (v : Nat × Nat × Bool) :
    missingRecords x=some v ↔ v.1=x.2.foldl max 0 ∧ v.1≠0 ∧ v.2.1=x.1 ∧ ¬v.2.2 := by
  obtain ⟨a,b,c⟩ := v
  simp [missingRecords];grind

def thirdTrust (earlier : Nat) : EarlyYears :=
  ⟨1800,[⟨4,900,100,0,2,earlier⟩,⟨2,1800,360,0,0,0⟩]⟩

theorem thousand_dollar_boundary :
   applyYears (thirdTrust 99)=some ([⟨4,900,100,0⟩,⟨2,900,180,0⟩],false) ∧
   applyYears (thirdTrust 100)=some ([⟨4,900,0,0⟩,⟨2,900,180,0⟩],false) := by
  decide +kernel
end TaxLaw.FiduciaryLaw
