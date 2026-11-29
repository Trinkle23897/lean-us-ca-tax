import TaxLaw.HealthAccounts
import TaxLaw.CompensationReturn

namespace TaxLaw.Medical
open TaxCode.Individual Lean

structure Contribution where
  wholeYear : Month
  own : Nat
  employer106 : Nat
  interest : Nat
  deriving Repr, ToJson, FromJson

structure Shared where
  person : Personal.Input
  taxpayer : Contribution
  spouse : Contribution
  agreeFirstDollars : Option Nat
  /-- Both continuously eligible. No Archer MSA, IRA funding,
      dispositions, distributions, last-month testing or excess. -/
  fullYearWithInterestOnlyAndNoOtherHealthAccounts : Bool
  deriving Repr, ToJson, FromJson

structure SharedReturn where
  firstLimit : Nat
  secondLimit : Nat
  deduction : Nat
  stateCompensationAndInterest : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def pristine (r : Personal.Input) :=
  let a := r.base.california.adjustments
  !r.base.household.canBeClaimedAsDependent && !r.base.california.spouseDependent &&
  r.base.california.residence.source?.isNone && r.hsa.isNone && r.base.household.hsaContributions == 0 &&
  a.employerHSA + a.otherAdditions + a.otherSubtractions == 0 && !(Personal.has2555 r)

def spouses (x : Shared) : Except String SharedReturn := do
  let r := x.person
  let h := r.base.household
  let s := r.base.california
  let a := x.taxpayer
  let b := x.spouse
  let some p := h.spouse | throw "Two eligible HSA holders needed"
  let j : Joint := ⟨h.head.age,p.age,a.wholeYear,b.wholeYear,0,0,x.agreeFirstDollars⟩
  if !x.fullYearWithInterestOnlyAndNoOtherHealthAccounts || h.filing != .mfj ||
      !pristine r || !wholeYear j then
    throw "Review 2025 coverage each month, spousal allocation, distributions and other accounts"
  let (al,bl) := split j
  if a.own+a.employer106 > al || b.own+b.employer106 > bl then
    throw "Check each HSA separately. Review excess contributions and individual catch-up rights"
  let ded := a.own+b.own
  let add := a.employer106+b.employer106+a.interest+b.interest
  let y ← Personal.calculate {r with base := {r.base with
    household := {h with hsaContributions := ded},
    california := {s with adjustments := {s.adjustments with otherAdditions := add}}}}
  return ⟨al,bl,ded,add,y⟩

structure Individual where
  person : Personal.Input
  msa : Archer
  paidOnTimeNoOtherSavingsProgramsOrDeductedCare : Bool
  deriving Repr, ToJson, FromJson
structure ArcherReturn where
  result : Return
  owner : Personal.Output
  deriving Repr, ToJson

def single (x : Individual) : Except String ArcherReturn := do
  let r := x.person
  let h := r.base.household
  let s := r.base.california
  let a := x.msa
  if !pristine r || !validMSA a || !x.paidOnTimeNoOtherSavingsProgramsOrDeductedCare ||
      h.filing != .single || h.otherIncome != 0 || h.seIncome != 0 ||
      h.wages < a.eligibleCompensationWithoutCommunityProperty || a.claimable ||
      r.child.isSome || r.withdrawal.isSome || s.otherTax63 != 0 ||
      r.pension?.isSome || r.selfEmployment?.isSome then
    throw "Review qualified MSA contributions, wages, medical expenses and disbursements"
  let c := assess a
  let reg ← Personal.calculate {r with base := {r.base with
    household := {h with otherIncome := (c.taxable:Int)-c.deductible},
    california := {s with otherTax63 := c.addCalifornia}}}
  return ⟨c, Remuneration.schedule2 reg c.addFederal⟩

def two (turns55 : Bool) : Shared :=
  let x := Cases.baseline
  let h := {x.base.household with
    filing := .mfj, head := {age := 55}, spouse := some {age := if turns55 then 55 else 54},
    wages := 130000, wagesSpouse := 60000}
  let m : Month := ⟨.family,6000,10000,true,false⟩
  ⟨{x with base := {x.base with household := h}},⟨m,4275,1000,35⟩,
    ⟨m,if turns55 then 5275 else 4275,0,50⟩,none,true⟩

def saving (excepted : Bool) : Individual :=
  let m : Month := ⟨.individual,3000,4000,true,false⟩
  ⟨Cases.baseline,⟨true,List.replicate 12 m,false,100000,1950,0,2000,400,
    if excepted then 1600 else 0⟩,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem both_older :
    let f := fun b => (spouses (two b)).toOption.map
      (fun z => (z.deduction,z.owner.federal.line.agi,z.owner.california.worldAGI))
    f true = some (9550,120450,131085) ∧ f false = some (8550,121450,131085) := by decide +kernel

theorem tax_vs_distribution :
    let f := fun b => (single (saving b)).toOption.map
      (fun z => (z.owner.federal.line.agi,z.result.addFederal,z.owner.california.otherTaxes))
    f true = some (99650,0,0) ∧ f false = some (99650,320,200) := by decide +kernel

end TaxLaw.Medical
