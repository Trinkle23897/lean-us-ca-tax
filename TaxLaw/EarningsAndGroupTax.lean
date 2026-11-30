import TaxLaw.ConsolidatedStockAccount
namespace TaxLaw.CompanyGroupLaw
open Lean
/-- Section 1552; post-1965 Reg. 1.1552-1(a). Work in a common
    denominator through the allocation, including the redistribution.
    A method requiring approval takes the approved schedule as evidence. -/
structure ShareTax where
  memberNumerators : List Nat
  denominator : Nat
  deriving Repr,DecidableEq,ToJson,FromJson

inductive LiabilityMethod where
  | income | separateTax | cappedIncome
  | other (approved : Bool) (allocation : ShareTax)
  deriving Repr,DecidableEq,ToJson,FromJson

structure TaxMember where
  adjustedIncome12 : Int
  adjustedSeparateTax : Nat
  deriving Repr,ToJson,FromJson

structure Allocations where
  requiredMembers : List TaxMember
  federalLiability : Nat
  firstElectionOrPermittedChange : Option LiabilityMethod
  deriving Repr,ToJson,FromJson

def positiveWeight (m : TaxMember) := m.adjustedIncome12.toNat

def proportional (x : Allocations) (w : TaxMember → Nat) :=
  let units := x.requiredMembers.map w
  ShareTax.mk (units.map (x.federalLiability * ·))
     (if x.federalLiability==0 then 1 else units.sum)

structure Limited where
  capped : Nat
  removed : Nat
  room : Nat
  deriving DecidableEq,Repr

def roomAt (tax d : Nat) (m : TaxMember) :=
   let initial := tax*positiveWeight m
   let ceiling := m.adjustedSeparateTax*d
   Limited.mk (min ceiling initial) (initial-ceiling) (ceiling-initial)

def entries (x : Allocations) :=
  x.requiredMembers.map (roomAt x.federalLiability (proportional x positiveWeight).denominator)
def lost (x : Allocations) := ((entries x).map Limited.removed).sum
def gainRoom (x : Allocations) := ((entries x).map Limited.room).sum

def redistribute (x : Allocations) :=
  let base := proportional x positiveWeight
  if lost x=0 then base else
  ShareTax.mk ((entries x).map fun t => t.capped*gainRoom x+t.room*lost x)
      (base.denominator*gainRoom x)

def candidate (x : Allocations) : Option ShareTax :=
  match x.firstElectionOrPermittedChange.getD .income with
  | .income => some (proportional x positiveWeight)
  | .separateTax => some (proportional x TaxMember.adjustedSeparateTax)
  | .cappedIncome => if lost x>gainRoom x then none else some (redistribute x)
  | .other approved q => if approved then some q else none

def Balanced (x : Allocations) (v : ShareTax) :=
  0<v.denominator ∧ x.requiredMembers≠[] ∧
  v.memberNumerators.length=x.requiredMembers.length ∧
  v.memberNumerators.sum=x.federalLiability*v.denominator
  deriving Decidable

def taxShares (x : Allocations) :=
   (candidate x).filter fun q => decide (Balanced x q)

def SelectedLiability (x : Allocations) (v : ShareTax) : Prop :=
   match x.firstElectionOrPermittedChange with
   | none | some .income => v=proportional x positiveWeight
   | some .separateTax => v=proportional x TaxMember.adjustedSeparateTax
   | some .cappedIncome => lost x≤gainRoom x ∧ v=redistribute x
   | some (.other approved q) => approved ∧ v=q

theorem first_election_allocates_exactly_once (x : Allocations) (v : ShareTax) :
    taxShares x=some v ↔ Balanced x v ∧ SelectedLiability x v := by
   have h : candidate x=some v ↔ SelectedLiability x v := by
      cases g : x.firstElectionOrPermittedChange with
      | none => simp [candidate,SelectedLiability,g,eq_comm]
      | some m => cases m <;> simp [candidate,SelectedLiability,g,eq_comm]
   cases q : candidate x <;> simp [taxShares,Option.filter,q,←h];grind

/-- No member can be allocated more than their separate liability
    under the third method. The residual is proportional to room. -/
theorem within_ceiling (t base room excess : Nat) (m : TaxMember)
    (h : excess≤room) :
    let r := roomAt t base m
    r.capped*room+r.room*excess≤(m.adjustedSeparateTax*base)*room := by
  have a : (roomAt t base m).capped+(roomAt t base m).room=m.adjustedSeparateTax*base := by
    simp [roomAt];omega
  dsimp
  rw [←a,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

def threeMembers (method : Option LiabilityMethod) : Allocations :=
   ⟨[⟨80,10⟩,⟨20,25⟩,⟨-7,5⟩],20,method⟩

theorem cap_and_reallocate :
    taxShares (threeMembers none)=some ⟨[1600,400,0],100⟩ ∧
    taxShares (threeMembers (some .cappedIncome))=some ⟨[2600000,2300000,300000],260000⟩ := by
  decide +kernel
end TaxLaw.CompanyGroupLaw
