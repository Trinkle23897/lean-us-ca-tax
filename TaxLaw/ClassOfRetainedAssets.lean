import TaxLaw.CompulsoryAdjustments
namespace TaxLaw.PropertyPartnerLaw
open Lean
/-- Validate a proposed allocation under §755(a),(b). This is
    after separating capital assets and §1231(b) from other assets,
    applying the governing allocation regulations, and identifying
    reallocations required by (c). -/
structure Direction where
 distribution : Bool
 originalCapitalClass : Bool
 recipientCapitalClass : Bool
 protectedPartnerStock : Bool
 basis : Nat
 value : Nat
 proposed : Int
 methodPermittedByRegulations : Bool
 deriving Repr,FromJson,ToJson

abbrev nearer (x : Direction) :=
 ((x.value:Int)-x.basis-x.proposed).natAbs < ((x.value:Int)-x.basis).natAbs
def accept (q : Direction) :=
 q.originalCapitalClass == q.recipientCapitalClass &&
  (q.basis : Int)+q.proposed≥0 && (q.methodPermittedByRegulations || decide (nearer q)) &&
  !(q.distribution && q.proposed<0 && q.protectedPartnerStock)
theorem same_class (q : Direction) (v : Bool) :
 some (accept q)=some v ↔ (v=true ↔
     q.originalCapitalClass=q.recipientCapitalClass ∧ -(q.basis:Int)≤q.proposed ∧
     (q.methodPermittedByRegulations ∨ nearer q) ∧
     (q.distribution ∧ q.protectedPartnerStock → q.proposed≥0)) := by
 cases v <;>simp [accept] <;>grind

/-- Proposed decreases have already been allocated between the two
    mutually exclusive limits. 'otherAfter' excludes protected stock. -/
structure Blocked where
 classDecrease : Nat
 sameClassCapacity : Nat
 otherwiseToStock : Nat
 otherAfter : Nat
 laterSameClassAuthorized : Nat
 deriving Repr,FromJson,ToJson
def delayed (q : Blocked) :=
 let (immediate,carry,gain) := FirmPartner.reduce
   ⟨q.classDecrease,q.sameClassCapacity,q.otherwiseToStock,q.otherAfter⟩
 (immediate,min carry q.laterSameClassAuthorized,carry-q.laterSameClassAuthorized,gain)
theorem blocked_stock (q : Blocked) (v : Nat × Nat × Nat × Nat) :
 some (delayed q)=some v ↔
   v.1+v.2.1+v.2.2.1+v.2.2.2=q.classDecrease+q.otherwiseToStock ∧
   v.2.2.2=q.otherwiseToStock-q.otherAfter ∧
   v.2.2.1=q.classDecrease-(q.sameClassCapacity+q.laterSameClassAuthorized) ∧
   v.2.1+v.2.2.1=q.classDecrease-q.sameClassCapacity := by
 rcases v with ⟨a,b,c,d⟩;simp only [delayed,FirmPartner.reduce,Option.some.injEq,Prod.mk.injEq];omega

/-- One hypothetical §704(c)(1)(B) distribution. The asset was
    contributed by this distributee. Tracing and returned own portions
    must first be split, including §737(d)(1)'s entity exception. -/
structure Retained where
 givenOn : California.Date
 distributedOn : California.Date
 heldByPartnershipImmediatelyBefore : Bool
 excludedReturnedPortion : Bool
 hypotheticalGainOrLoss : Int
 deriving Repr,FromJson,ToJson
def recentPart (q : Retained) :=
 let cut := ISO.afterMonths q.givenOn 84
 if !(q.givenOn.valid && q.distributedOn.valid2025 && cut.valid && q.givenOn.stamp≤q.distributedOn.stamp)
 then none
 else some (if q.heldByPartnershipImmediatelyBefore && !q.excludedReturnedPortion &&
                  q.distributedOn.stamp<cut.stamp then q.hypotheticalGainOrLoss else 0)

theorem in_net_gain (q : Retained) (v : Int) :
 recentPart q=some v ↔ q.givenOn.valid ∧ q.distributedOn.valid2025 ∧ (ISO.afterMonths q.givenOn 84).valid ∧
  q.givenOn.stamp≤q.distributedOn.stamp ∧
  v=(if q.heldByPartnershipImmediatelyBefore ∧ ¬q.excludedReturnedPortion ∧
       q.distributedOn.stamp<(ISO.afterMonths q.givenOn 84).stamp then q.hypotheticalGainOrLoss else 0) := by
 simp [recentPart];grind

/-- Already netted separately by character, in input order. Negative
    groups reduce the cap but never receive a share of taxable gain. -/
def netted (q : Nat × List Int) :=
 let g := min q.1 q.2.sum.toNat
 let positives := q.2.map Int.toNat
 (g, Assignment.mk (max 1 positives.sum) (positives.map (fun n => n*g)))

private theorem pos_total (l : List Int) : l.sum.toNat ≤ (l.map Int.toNat).sum := by
 induction l <;>simp_all;omega
private theorem mult_total (l : List Nat) (n : Nat) : (l.map (· * n)).sum=l.sum*n := by
 induction l <;>simp_all [Nat.add_mul]

theorem proportionate (q : Nat × List Int) (v : Nat × Assignment) :
 some (netted q)=some v ↔
  v.1=min q.1 q.2.sum.toNat ∧ v.2.denominator=max 1 (q.2.map Int.toNat).sum ∧
  v.2.numerators=q.2.map (fun n=>n.toNat*v.1) ∧
  v.2.numerators.sum=v.2.denominator*v.1 := by
 rcases v with ⟨g,d,l⟩
 simp only [netted,Option.some.injEq,Prod.mk.injEq,Assignment.mk.injEq]
 constructor
 · rintro ⟨rfl,rfl,rfl⟩
   refine ⟨rfl,rfl,by simp,?_⟩
   rw [mult_total]
   have h:=pos_total q.2
   by_cases z:(q.2.map Int.toNat).sum<1
   · have k:q.2.sum.toNat=0 := by omega
     simp [k]
   · congr 1; omega
 · rintro ⟨rfl,rfl,rfl,h⟩;simp
end TaxLaw.PropertyPartnerLaw
