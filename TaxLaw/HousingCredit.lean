import TaxLaw.Dependents

namespace TaxLaw.PersonalCredit
open SourceReading Lean TaxCode.Individual

-- Use checked/preclassified dependents only. An FTB substitute
-- identifier requires ineligibility for the ordinary identification.
inductive Id6109 where
  | correct | ineligibleAlternative (ftbAccepts : Bool) | missing
def usable : Id6109 → Bool
  | .correct => true
  | .ineligibleAlternative ok => ok
  | .missing => false

structure Exemption where
  household : Household
  verifiedIds : List Id6109
  spouseClaimed : Bool
  federalAGI : Int
  mfsBlindSpouseNoGrossIncomeNotDependent : Bool

def creditLoss (s : Filing) (agi : Int) :=
  let step := if s == .mfs then 1250 else 2500
  6*((California.pos (agi-California.threshold s)+step-1)/step)

def exempt2025 (x : Exemption) :=
  let h := x.household
  let ds := (h.dependents.zip x.verifiedIds).filterMap (fun (d,id) => if usable id then some d else none)
  let extra := if h.filing == .mfs && x.mfsBlindSpouseNoGrossIncomeNotDependent
    then max 0 (153-creditLoss h.filing x.federalAGI) else 0
  California.exemption {h with dependents := ds} x.spouseClaimed x.federalAGI + extra

def personalCA : Article "CA:17054" := ⟨direct
  (fun x : Exemption => x.verifiedIds.length == x.household.dependents.length) exempt2025⟩

-- Proration is downstream of the reduction. Joint units incur two
-- reductions; separate filers use half the step.
def phaseCA : Article "CA:17054.1" := ⟨direct (fun _ : Filing × Int => true)
  (fun (f,agi) => (creditLoss f agi,"reduce applicable unit credits with zero floor before proration"))⟩

theorem first_dollar (f : Filing) :
    creditLoss f (California.threshold f) = 0 ∧ creditLoss f (California.threshold f+1) = 6 := by
  cases f <;> decide +kernel

inductive ProrateKind where | renter | otherState | whollyCalifornia | pte | normal
def allocated (c : ProrateKind) (amount : Nat) (taxableFraction10000 : Nat) : Option Nat :=
  match c with
  | .renter | .otherState => none -- use separate rules
  | .whollyCalifornia | .pte => some amount
  | .normal => some (California.portion amount taxableFraction10000).toNat

def partialCredit : Article "CA:17055" := ⟨direct (fun p : ProrateKind × Nat × Nat => p.2.2 ≤ 10000)
  (fun p => allocated p.1 p.2.1 p.2.2)⟩

structure FamilyCase where
  status : Filing
  maintainsMoreThanHalf : Bool
  qualifiesHOHorSurviving : Bool
  spouseApartEntireYear : Bool
  spouseApartLastSixMonths : Bool
  legalCustodyArrangementAndQualifiedDescendant : Bool
  days : Nat
  maintainedDependentParentHome : Bool
  base : Nat

def jointCustody (s : FamilyCase) :=
  (s.status == .single || (s.status == .mfs && s.spouseApartEntireYear)) &&
  s.legalCustodyArrangementAndQualifiedDescendant && s.days ≥ 146 && s.days ≤ 219
def familyType (s : FamilyCase) : California.FamilyCredit :=
  if !s.maintainsMoreThanHalf || s.qualifiesHOHorSurviving then .noClaim
  else if jointCustody s then .jointCustody
  else if s.status == .mfs && s.spouseApartLastSixMonths && s.maintainedDependentParentHome then
    .dependentParent else .noClaim

def custody : Article "CA:17054.5" := ⟨direct (fun _ : FamilyCase => true)
  (fun x => California.familyCredit x.status x.base (familyType x))⟩
theorem excluded_head (x : FamilyCase) (head : x.qualifiesHOHorSurviving) :
    familyType x = .noClaim := by simp [familyType,head]

structure FormerHead where
  age : Nat
  adjusted : Int
  taxable : Nat
  headYearForSamePerson : Nat
  deathYear : Nat
def recent (n : Nat) := n == 2023 || n == 2024
def former : Article "CA:17054.7" := ⟨direct (fun _ : FormerHead => true)
  (fun x => California.seniorHead x.age x.adjusted x.taxable
    (recent x.headYearForSamePerson && recent x.deathYear))⟩

-- §17053.5(c)–(e) and 540NR Qualification Record. For the coupled
-- CLI case, both joint filers must have the same residency period.
structure Premises where
  principalCAAtLeastHalfYear : Bool
  exemptMoreThanHalfYear : Bool
  possessoryTaxOrEquivalent : Bool
  majorityWithPersonWhoClaimedTenant : Bool
  ownHomeownerExemption : Bool
  spouseHomeownerExemption : Bool
  separateResidencesAllYear : Bool
  fullResidentMonths : Nat
  deriving ToJson, FromJson, Repr

def renterEligible (x : Premises) :=
  x.fullResidentMonths ≥ 6 && x.fullResidentMonths ≤ 12 && x.principalCAAtLeastHalfYear &&
    (!x.exemptMoreThanHalfYear || x.possessoryTaxOrEquivalent) &&
    !x.majorityWithPersonWhoClaimedTenant && !x.ownHomeownerExemption &&
    (!x.spouseHomeownerExemption || x.separateResidencesAllYear)

def monthly (annual months : Nat) := annual*months/12
def rentGiven (p : Premises) (f : Filing) (agi : Int) (allocation : California.Rent) :=
  if renterEligible p then monthly (California.renter f agi allocation).toNat p.fullResidentMonths else 0
def tenant : Article "CA:17053.5" :=
  ⟨direct (fun x : Premises × Filing × Int × California.Rent => x.1.fullResidentMonths ≤ 12)
    (fun (s,f,agi,k) => rentGiven s f agi k)⟩

theorem cannot_claim_both (x : Premises) (f : Filing) (agi : Int) (k : California.Rent)
    (owner : x.ownHomeownerExemption) : rentGiven x f agi k = 0 := by
  simp [rentGiven,renterEligible,owner]

theorem six_to_eleven :
    (List.range 6).map (fun i => monthly 60 (i+6)) = [30,35,40,45,50,55] ∧
    (List.range 6).map (fun i => monthly 120 (i+6)) = [60,70,80,90,100,110] := by decide +kernel

structure RentClaim where
  owner : Personal.Input
  rented : Premises
  verifiedNoMixedSpouseSeparateOrHalfAllocation : Bool
  deriving Repr, ToJson, FromJson

structure TenantReturn where
  months : Nat
  eligibleBeforeAGILimit : Bool
  allowedBeforeTaxLimit : Nat
  changeInStateNetTax : Int
  owner : Personal.Output
  deriving Repr, ToJson

def withRent (v : RentClaim) : Except String TenantReturn := do
  let x := v.owner
  let p := v.rented
  let f := x.base.household.filing
  let c := x.base.california
  let n := p.fullResidentMonths
  let consistent := match c.residence with
    | .resident => n == 12
    | .partYear _ => n < 12
    | .nonresident _ => n == 0
  if !v.verifiedNoMixedSpouseSeparateOrHalfAllocation || !consistent || f == .mfs ||
    (f == .mfj && p.separateResidencesAllYear) || c.claims.rent != .noClaim || c.claims.otherB > 0 then
    throw "Verify months, qualifications and perjury declaration. No MFS, mixed spouses or prior rent credit."
  let r ← Personal.calculate x
  let amt := rentGiven p f r.california.worldAGI .ordinary
  let revised := {c with claims := {c.claims with otherB := amt}}
  let q ← Personal.calculate {x with base := {x.base with california := revised}}
  return ⟨n,renterEligible p,amt,q.california.netTax-r.california.netTax,q⟩

def tenantSample (n : Nat) : RentClaim :=
  let a := California.Examples.nonresidentCase
  let c := {a.california with residence := .partYear ⟨32000,0⟩}
  let b := {a with household := {a.household with wages := 50000},california := c}
  ⟨{base := b},⟨true,false,false,false,false,false,false,n⟩,true⟩

set_option maxRecDepth 100000 in
theorem partial_tenant_changes :
    (withRent (tenantSample 6)).toOption.map (·.changeInStateNetTax) = some (-30) ∧
    (withRent (tenantSample 9)).toOption.map (·.changeInStateNetTax) = some (-45) := by decide +kernel

end TaxLaw.PersonalCredit
