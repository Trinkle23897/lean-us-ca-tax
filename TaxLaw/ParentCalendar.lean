import TaxLaw.ChildAllocation
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual (Filing)
open OrdinaryBase (ReleaseDocument)
-- Two divorced, unmarried, full-year CA parents age 35. All claimable
-- residence days agree with custody nights, total 365. No third home
-- or claimant. The child is an unmarried son or daughter age 1..12,
-- lives in CA, has no earnings or self-support, was alive throughout.
-- Residence, dependency and joint-custody days may differ outside
-- this domain. Documentation of each premise is required at entry.
structure Adult where
  home : Kin.Cost
  childSupport : Nat
  wage : Nat
  taxableDepositInterest : Nat
  employmentSSN : Bool
  deriving ToJson,FromJson,Repr

structure Form8332 where
  signedByFirstParent : Bool
  declaration : ReleaseDocument
  effectiveRevocationCopyAttached : Bool
  deriving ToJson,FromJson,Repr
structure Calendar where
  first : Adult
  second : Adult
  nightsWithFirst : Nat
  arrangementUnderOrder : Bool
  unrelatedSupport : Nat
  document : Option Form8332
  childBorn : California.Date
  childEmploymentSSN : Bool
  countedDaysEqualNightsAndAllOtherChildConditionsVerified : Bool
  deriving ToJson,FromJson,Repr

def adult (c : Calendar) (b : Bool) := if b then c.first else c.second
def days (c : Calendar) (b : Bool) := if b then c.nightsWithFirst else 365-c.nightsWithFirst
def residentChild (c : Calendar) (b : Bool) := decide (183 ≤ days c b)
def livesWithFirst (c : Calendar) := residentChild c true
def transferInput (c : Calendar) : Exception152 :=
  let paid := fun b => OrdinaryBase.CostParent.mk (adult c b).childSupport false 0
  ⟨⟨.decree,paid (livesWithFirst c),paid (!livesWithFirst c),c.unrelatedSupport,365,false⟩,
   (c.document.map fun d => OrdinaryBase.CustodyBasis.current d.declaration).getD .noRelease,true,false⟩
def relinquished (c : Calendar) := released (transferInput c)
def claims (c : Calendar) (b : Bool) := residentChild c b != relinquished c
def onlyHead (c : Calendar) (b : Bool) := residentChild c b && Kin.maintains (adult c b).home
def fileAs (c : Calendar) (b : Bool) := if onlyHead c b then Filing.hoh else .single
def legalHome (c : Calendar) (b : Bool) (net : Nat) : CareHome :=
  ⟨fileAs c b,(adult c b).home,onlyHead c b,false,false,.naturalOrAdopted,false,claims c b,
    if c.arrangementUnderOrder then .underDissolution else .noQualifyingInstrument,days c b,.none,net⟩

theorem nights_resolve (c : Calendar) (b : Bool) :
    residentChild c b = true ↔ b = livesWithFirst c := by
  cases b <;> simp [livesWithFirst,residentChild,days] <;> omega
theorem unique_claimant (c : Calendar) (b : Bool) :
    claims c b = true ↔
     (¬ IsReleased (transferInput c) ∧ b = livesWithFirst c) ∨
     (IsReleased (transferInput c) ∧ b ≠ livesWithFirst c) := by
  have t := (release_grounds (transferInput c) (relinquished c)).mp rfl
  have r := nights_resolve c b
  unfold claims
  grind
theorem multiple_benefits (c : Calendar) (b : Bool)
    (eligible : choice (legalHome c b 0) = .jointCustody) :
    146 ≤ days c b ∧ days c b ≤ 182 ∧ b ≠ livesWithFirst c ∧
    (claims c b ↔ IsReleased (transferInput c)) := by
  obtain ⟨k,g⟩ := (allowed_ground _ _).mp eligible
  have r := nights_resolve c b
  have q := unique_claimant c b
  simp [paysForHouse,legalHome,onlyHead,Kin.maintains] at k
  have n := g.2.2.2.2.1
  change 146 ≤ days c b at n
  grind [residentChild]

def paperComplete (c : Calendar) (d : Form8332) :=
  d.signedByFirstParent == livesWithFirst c &&
  (match d.declaration.writing with | .form8332OrSinglePurposeEquivalent => true | _ => false) &&
  d.declaration.signedUnconditionalNonclaimDesignatesOtherAndYear &&
  (if d.declaration.revocationCovers2025AndReasonableWrittenNoticeYear.any (· < 2025) then
     d.effectiveRevocationCopyAttached else d.declaration.attachedThisYear)
def proven (c : Calendar) :=
  c.countedDaysEqualNightsAndAllOtherChildConditionsVerified &&
    c.nightsWithFirst ≤ 365 && c.childBorn.valid && 2013 ≤ c.childBorn.year && c.childBorn.year ≤ 2024 &&
    c.first.childSupport+c.second.childSupport+c.unrelatedSupport > 0 &&
    c.first.home.paid ≤ c.first.home.total && c.second.home.paid ≤ c.second.home.total &&
    c.document.all (paperComplete c)

def sharedCase (secondDays : Nat) (sign : Bool) : Calendar :=
 ⟨⟨⟨12000,9000⟩,10000,28000,0,true⟩,⟨⟨23000,19000⟩,11000,52000,0,true⟩,
  365-secondDays,true,0,if sign then some ⟨true,⟨.form8332OrSinglePurposeEquivalent,true,true,none⟩,false⟩
   else none,⟨2021,6,1⟩,true,true⟩
end TaxLaw.ParentLaw
