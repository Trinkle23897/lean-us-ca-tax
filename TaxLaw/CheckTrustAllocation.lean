import TaxLaw.WhichFiduciariesReside
import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckTrustAllocation
open Lean StatutoryCheck TrustIncome California.Enterprise

open FiduciaryLaw (Seat location)

/-- Analyze income tranches with homogeneous rights. Contingent rights to
    the retained balance go in a different tranche from vested amounts. -/
structure Person where
  resident : Bool
  noncontingent : Bool
  interestUnits : Nat
  deriving Repr, FromJson, ToJson

structure Tranche where
  californiaSource : Nat
  otherSources : Nat
  fiduciaries : List Seat
  beneficiaries : List Person
  deriving Repr, FromJson, ToJson

def vested (f : Tranche) := f.beneficiaries.filter (·.noncontingent)

def situs (f : Tranche) (weighted : Bool) : Situs :=
  let vs := vested f
  let measure := fun people : List Person =>
    if weighted then (people.map (·.interestUnits)).sum else people.length
  ⟨false,false,f.californiaSource,f.otherSources,
    ⟨(f.fiduciaries.filter location).length,f.fiduciaries.length⟩,
    ⟨measure (vs.filter (·.resident)),measure vs⟩,true⟩

inductive Topic where
  | estateOrTrust | twoFiduciaries | twoBeneficiaries
  deriving DecidableEq

inductive Matter where
  | estate (residentDecedent foreignEstate1040NR : Bool) (here elsewhere : Nat)
  | trust (facts : Tranche)
  deriving Repr, FromJson, ToJson

inductive Output where
  | estate (taxable : Nat)
  | trust (sources trusteeShare beneficiaryShare total : Nat)
  | reconcile (trusteeShare scheduleGTotal interestTotal : Nat) (allFiduciariesNonresident : Bool)
  deriving Repr, DecidableEq, ToJson

def includes (a : Topic) (f : Tranche) : Bool :=
  match a with
  | .estateOrTrust => true
  | .twoFiduciaries => f.fiduciaries.length > 1
  | .twoBeneficiaries => f.beneficiaries.length > 1

def Known (f : Tranche) : Prop :=
  f.fiduciaries ≠ [] ∧ ∀ x ∈ f.beneficiaries, x.noncontingent → x.interestUnits > 0

def ready (f : Tranche) :=
  !f.fiduciaries.isEmpty && (vested f).all (·.interestUnits > 0)

theorem known_roles (f : Tranche) : ready f ↔ Known f := by
  simp [ready, Known, vested, List.all_eq_true]; grind

def incomplete : Outcome Output := .needs "Establish the fiduciaries and shares for this income tranche."
def foreignReturn : Outcome Output := .needs
  "Apply the Form 541 foreign-estate instructions and verify California residence and the allocation."

def run (a : Topic) : Matter → Outcome Output
  | .estate resident foreign here rest =>
    if a != .estateOrTrust then .outside
    else if foreign then foreignReturn
    else .ordinary (.estate (if resident then here+rest else here))
  | .trust f =>
    if !includes a f then .outside
    else if !ready f then incomplete
    else
      let head := situs f false
      let byShare := situs f true
      if taxedHere head != taxedHere byShare then
        .special (.reconcile (first head) (taxedHere head) (taxedHere byShare)
          (head.trusteeCounts.here == 0))
      else .ordinary (.trust f.californiaSource (first head) (second head) (taxedHere head))

/-- The second residential allocation draws only on the amount left by
    the first. Both denominators exclude contingent beneficiaries. -/
def Here (f : Tranche) (weighted : Bool) (trustee remainder total : Nat) : Prop :=
  let g := (situs f weighted).noncontingentBeneficialInterests
  trustee = DRD.ratio (f.fiduciaries.filter location).length f.fiduciaries.length f.otherSources ∧
  remainder = DRD.ratio g.here g.total (f.otherSources-trustee) ∧
  total = f.californiaSource + trustee + remainder

theorem totals (f : Tranche) (weighted : Bool) (x y z) :
    Here f weighted x y z ↔
      x = first (situs f weighted) ∧ y = second (situs f weighted) ∧
      z = taxedHere (situs f weighted) := by
  simp [Here, first,second,taxedHere,situs,Nat.add_assoc]
  grind

def Law (a : Topic) (q : Matter) (v : Outcome Output) : Prop :=
  match q with
  | .estate resident foreign here rest =>
    (a ≠ .estateOrTrust ∧ v = .outside) ∨
    (a = .estateOrTrust ∧
      ((foreign ∧ v = foreignReturn) ∨
       (¬foreign ∧ v = .ordinary (.estate (here + if resident then rest else 0)))))
  | .trust f =>
    (¬includes a f ∧ v = .outside) ∨
    (includes a f ∧ ¬Known f ∧ v = incomplete) ∨
    (includes a f ∧ Known f ∧ ∃ i j total x y weighted,
      Here f false i j total ∧ Here f true x y weighted ∧
      ((total = weighted ∧ v = .ordinary (.trust f.californiaSource i j total)) ∨
       (total ≠ weighted ∧ v = .special (.reconcile i total weighted
         ((f.fiduciaries.filter location).length == 0)))))

theorem agrees (a : Topic) (q : Matter) (v) : run a q = v ↔ Law a q v := by
  cases q
  case estate r f h b => cases r <;> simp [run,Law] <;> grind
  case trust f =>
    simp only [Law,run,← known_roles,totals,and_assoc]
    have h : (situs f false).trusteeCounts.here = (f.fiduciaries.filter location).length := rfl
    grind

def mixed : Tranche :=
  ⟨0,90000,[.corporate true,.natural false,.natural false],
    [⟨true,true,1⟩,⟨false,true,1⟩,⟨true,false,0⟩]⟩

def differentRights : Tranche :=
  ⟨0,100000,[.corporate false],[⟨true,true,1⟩,⟨false,true,3⟩]⟩

def allocation (a : Topic) : Rule :=
  rule (Law a) (run a) (agrees a)
    (.trust (if a = .twoBeneficiaries then differentRights else mixed))

theorem vesting_and_interests :
    run .estateOrTrust (.estate false false 100 900) = .ordinary (.estate 100) ∧
    run .estateOrTrust (.estate false true 100 900) = foreignReturn ∧
    run .estateOrTrust (.trust mixed) = .ordinary (.trust 0 30000 30000 60000) ∧
    (scheduleG (situs mixed false)).toOption = some ⟨0,0,30000,30000,60000,30000⟩ ∧
    run .twoBeneficiaries (.trust differentRights) = .special (.reconcile 0 50000 25000 true) ∧
    run .twoFiduciaries (.trust {differentRights with fiduciaries := [.natural true, .natural false]}) =
      .special (.reconcile 50000 75000 62500 false) := by
  decide +kernel

structure BeneficiaryAmount where
  nonresidentForPeriod : Bool
  throughTrustOrEstate : Bool
  incomeHere : Int
  incomeElsewhere : Int
  deductionsHere : Int
  deductionsElsewhere : Int
  deriving Repr, FromJson, ToJson

inductive Net where
  | sourceNet (included excluded : Int)
  deriving Repr, DecidableEq, ToJson

def takeSources (q : BeneficiaryAmount) : Outcome Net :=
  if q.nonresidentForPeriod && q.throughTrustOrEstate then
    .ordinary (.sourceNet (q.incomeHere - q.deductionsHere) (q.incomeElsewhere - q.deductionsElsewhere))
  else .outside

def Limits (q : BeneficiaryAmount) (v : Outcome Net) : Prop :=
  ((¬q.throughTrustOrEstate ∨ ¬q.nonresidentForPeriod) ∧ v = .outside) ∨
  (q.throughTrustOrEstate ∧ q.nonresidentForPeriod ∧ ∃ included excluded,
    included + q.deductionsHere = q.incomeHere ∧
    excluded + included + q.deductionsHere + q.deductionsElsewhere = q.incomeHere + q.incomeElsewhere ∧
    v = .ordinary (.sourceNet included excluded))

theorem nonresident_limit (q : BeneficiaryAmount) (v) : takeSources q = v ↔ Limits q v := by
  have adds (i j : Int) :
      (i + q.deductionsHere = q.incomeHere ∧
       j + i + q.deductionsHere + q.deductionsElsewhere = q.incomeHere + q.incomeElsewhere) ↔
      i = q.incomeHere - q.deductionsHere ∧ j = q.incomeElsewhere - q.deductionsElsewhere := by omega
  unfold Limits
  simp only [← and_assoc,adds]
  simp only [and_assoc,takeSources]
  grind

def beneficiary : Rule :=
  rule Limits takeSources nonresident_limit ⟨true,true,3000,80000,3250,10000⟩

end TaxLaw.CheckTrustAllocation
