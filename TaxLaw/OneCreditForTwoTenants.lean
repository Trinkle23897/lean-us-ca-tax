import TaxLaw.AnnualCaliforniaRenterCredit
namespace TaxLaw.StateCreditLaw
open Lean
/-- Spouses filing separately. A full-credit election on Form 540
    requires two full-year qualified renters sharing the same premises. -/
inductive Allocation where
 | halves | first | second
 deriving Repr,ToJson,FromJson,DecidableEq

structure SpouseRent where
  first : Tenant
  second : Tenant
  sameRental : Bool
  firstAGI : Int
  secondAGI : Int
  choice : Allocation
  deriving Repr,ToJson,FromJson

def halfOfMarried (x : Tenant) (agi : Int) :=
  rental2025 ⟨x,.mfs,agi,.ordinary⟩

theorem share_per_full_month (x : Tenant) (agi : Int) :
  (OnLease x ∧ agi≤53994 → halfOfMarried x agi=5*x.occupancy.fullResidentMonths) ∧
  (¬OnLease x ∨ agi>53994 → halfOfMarried x agi=0) ∧ halfOfMarried x agi≤60 := by
  have h := (annual_amount_before_net_tax ⟨x,.mfs,agi,.ordinary⟩ _).mp rfl
  simp [Rules.Clauses,annualChoice,singleLimit,California.narrow] at h
  unfold halfOfMarried
  have ok : OnLease x → x.occupancy.fullResidentMonths≤12 := fun p => p.2.2.2.1
  by_cases rented : OnLease x
  · specialize ok rented
    simp only [rented,not_true_eq_false,true_implies,true_and,false_or] at h ⊢
    omega
  · simp [rented] at h ⊢
    omega

def consistentSpouses (q : SpouseRent) :=
  let a := q.first.occupancy
  let b := q.second.occupancy
  a.ownHomeownerExemption == b.spouseHomeownerExemption &&
  a.spouseHomeownerExemption == b.ownHomeownerExemption &&
  a.separateResidencesAllYear == b.separateResidencesAllYear &&
  !(q.sameRental && a.separateResidencesAllYear) &&
  a.fullResidentMonths≤12 && b.fullResidentMonths≤12

def twoShares (q : SpouseRent) : Option (Nat × Nat) :=
  let a := halfOfMarried q.first q.firstAGI
  let b := halfOfMarried q.second q.secondAGI
  if !consistentSpouses q then none else
  if q.choice==.halves then some (a,b)
  else if q.sameRental && a==60 && b==60 then
     some (if q.choice==.first then (120,0) else (0,120))
  else none

theorem exactly_one_credit (x : SpouseRent) (v : Nat × Nat) :
   twoShares x=some v ↔ consistentSpouses x ∧
    let f := halfOfMarried x.first x.firstAGI
    let s := halfOfMarried x.second x.secondAGI
    v.1+v.2=f+s ∧ v.1+v.2≤120 ∧
     ((x.choice=.halves ∧ v=(f,s)) ∨
       (x.sameRental ∧ f=60 ∧ s=60 ∧
          ((x.choice=.first ∧ v.2=0) ∨ (x.choice=.second ∧ v.1=0)))) := by
  have l := (share_per_full_month x.first x.firstAGI).2.2
  have r := (share_per_full_month x.second x.secondAGI).2.2
  obtain ⟨a,b⟩:=v
  cases c : x.choice <;> simp [twoShares,c] <;> grind

structure RentingPair where
  first : Personal.Input
  second : Personal.Input
  firstLease : Tenant
  secondLease : Tenant
  shared : Bool
  choice : Allocation
  communityAllocationsAndNoOtherRentClaimVerified : Bool
  deriving Repr,ToJson,FromJson

structure RentedReturns where
  creditBeforeLimits : Nat × Nat
  first : Personal.Output
  second : Personal.Output
  changeInCaliforniaNet : Int × Int
  combinedNet : Int
  deriving Repr,ToJson

def matchesPeriod (q : Personal.Input) (t : Tenant) :=
  let m := t.occupancy.fullResidentMonths
  q.base.california.claims.rent==.noClaim && match q.base.california.residence with
  | .resident => m==12
  | .partYear _ => decide (m<12)
  | .nonresident _ => m==0

def rentalInput (x : Personal.Input) (n : Nat) :=
  let c := x.base.california
  let updated := {c with claims:={c.claims with otherB:=c.claims.otherB+n}}
  {x with base:={x.base with california:=updated}}

def twoAGIs (x : RentingPair) (p : Personal.Output × Personal.Output) : SpouseRent :=
  ⟨x.firstLease,x.secondLease,x.shared,p.1.california.worldAGI,p.2.california.worldAGI,x.choice⟩

def rentalPair (x : RentingPair) : Except String RentedReturns := do
  if !x.communityAllocationsAndNoOtherRentClaimVerified ||
     !matchesPeriod x.first x.firstLease || !matchesPeriod x.second x.secondLease then
       throw "Confirm residency, allocated income, exclusive rent claims and periods."
  let p ← Personal.separatePair x.first x.second
  let some shares := twoShares (twoAGIs x p) | throw "Check eligibility to transfer the spouse's half."
  let r ← Personal.separatePair (rentalInput x.first shares.1) (rentalInput x.second shares.2)
  return ⟨shares,r.1,r.2,(r.1.california.netTax-p.1.california.netTax,r.2.california.netTax-p.2.california.netTax),
           r.1.netTax+r.2.netTax⟩

def bothRent (bothFull : Bool) : SpouseRent :=
  ⟨lease 12,lease (if bothFull then 12 else 9),true,42800,51000,.halves⟩
def wageTenant (pay : Int) : Personal.Input :=
  let h : TaxCode.Individual.Household := {filing:=.mfs,head:={age:=40},wages:=pay}
  let ca : California.Facts := {residence:=.resident,items:={propertyPaid:=0}}
  {base := ⟨2025,[],h,ca,some false,some false⟩}
def rentPair (q : Allocation) : RentingPair :=
   ⟨wageTenant 43000,wageTenant 10000,lease 12,lease 12,true,q,true⟩
end TaxLaw.StateCreditLaw
