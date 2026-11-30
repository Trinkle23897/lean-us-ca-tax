import TaxLaw.GrossBeforeApportionment
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Nonbusiness Allocated controls holding measure meets allocatedHere indicator)
open California.Enterprise (Factor singleSales)

def destination (x : Bool × Nonbusiness) : Option Nat :=
  if x.1 then none else some (controls x.2)

def ruleFor : Nonbusiness → Nat
  | .realRent .. | .movableRent .. => 25124
  | .realGain .. | .movableGain .. | .intangibleGain | .saleOfPartnership .. => 25125
  | .portfolioInterestOrDividend => 25126
  | .patentOrCopyright .. => 25127

theorem nonbusiness_only (x : Bool × Nonbusiness) (v : Option Nat) :
   some (destination x)=some v ↔
    (x.1 ∧ v=none) ∨ (¬x.1 ∧ v=some (ruleFor x.2)) := by
  have dest : controls x.2=ruleFor x.2 := by cases x.2 <;> rfl
  simp [destination,dest];grind

def hereFraction (home : Bool) : Nonbusiness → Factor
  | .realRent here | .realGain here => indicator here
  | .movableRent known atTransfer noOther =>
      if home ∧ noOther then ⟨1,1⟩ else known.getD (indicator atTransfer)
  | .movableGain here taxableThere =>
      if here ∨ (home ∧ ¬taxableThere) then ⟨1,1⟩ else ⟨0,1⟩
  | .intangibleGain | .portfolioInterestOrDividend | .patentOrCopyright none _ => indicator home
  | .saleOfPartnership intangible assets cost last =>
      if assets<2*intangible then last else cost
  | .patentOrCopyright (some use) untaxed =>
      if home then ⟨use.here+untaxed,use.total⟩ else use

theorem local_sourcing (x : Allocated) :
   measure x=hereFraction x.commercialDomicileHere x.category := by
  cases c : x.category <;> simp [Multistate.measure,Multistate.splitIncome,c,hereFraction,Multistate.partnerFactor,indicator]
  case patentOrCopyright days amount => cases days <;> cases x.commercialDomicileHere <;> simp
  all_goals grind

def rounded (income : Int) (r : Factor) : Int :=
  let amount := California.nearest (income.natAbs*r.here:Nat) r.total
  if income<0 then -amount else amount

theorem amount_at_ratio (income : Int) (p : Factor) (v : Int) :
   singleSales income p=some v ↔ Multistate.validShare p ∧ v=rounded income p := by
  simp [singleSales,Multistate.validShare,rounded];grind

def taxablePiece (code : Nat) (x : Allocated) :=
  if controls x.category=code then
    (allocatedHere x).map (fun money => (measure x,money))
  else none

theorem allocation_and_exact_share (code : Nat) (x : Allocated) (v : Factor × Int) :
    taxablePiece code x=some v ↔ ruleFor x.category=code ∧ meets x ∧
       v.1=hereFraction x.commercialDomicileHere x.category ∧ v.2=rounded x.net v.1 := by
  have a : controls x.category=ruleFor x.category := by cases x.category <;> rfl
  have b : meets x → Multistate.validShare (measure x) := by simp [meets];grind
  obtain ⟨f,i⟩ := v
  simp [taxablePiece,allocatedHere,Option.map_eq_some_iff,amount_at_ratio,a,←local_sourcing];grind

inductive IPUse where
  | patent (productionFabricationManufactureProcessingOrProduct : Bool)
  | copyright (printingOrPublicationOrigin : Bool)
  deriving Repr,ToJson,FromJson

def reflectsUse : IPUse → Bool
  | .patent x | .copyright x => x

structure RoyaltyPeriod where
  commercialHome : Bool
  usage : IPUse
  receiptsPermitDivision : Bool
  recordsShowUse : Bool
  amountHere : Nat
  usedInUntaxedState : Nat
  totalUsage : Nat
  net : Int
  deriving Repr,ToJson,FromJson

def copyrightOrPatent (x : RoyaltyPeriod) :=
  let r : Option Factor := if x.receiptsPermitDivision && x.recordsShowUse
      then some ⟨if reflectsUse x.usage then x.amountHere else 0,x.totalUsage⟩ else none
  Allocated.mk x.commercialHome (.patentOrCopyright r x.usedInUntaxedState) x.net

def patentIncome (x : RoyaltyPeriod) := taxablePiece 25127 (copyrightOrPatent x)

theorem unknown_location_to_domicile (x : RoyaltyPeriod) (v : Factor × Int) :
   patentIncome x=some v ↔
    meets (copyrightOrPatent x) ∧
    v.1=(if x.receiptsPermitDivision ∧ x.recordsShowUse then
       ⟨(if reflectsUse x.usage then x.amountHere else 0) +
         (if x.commercialHome then x.usedInUntaxedState else 0),x.totalUsage⟩
       else indicator x.commercialHome) ∧ v.2=rounded x.net v.1 := by
  unfold patentIncome
  rw [allocation_and_exact_share,←local_sourcing]
  by_cases a : x.receiptsPermitDivision ∧ x.recordsShowUse <;>
    simp [copyrightOrPatent,ruleFor,Multistate.measure,Multistate.splitIncome,a]
end TaxLaw.CompanyGroupLaw
