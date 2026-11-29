import TaxLaw.ChildCarryforward
namespace TaxLaw.ExclusionLaw
open Lean
-- §§135(c)(4), 137(b)(3), 23(b)(2). Inputs in this route
-- are the additive case after §§86, 219 and 469 with no
-- feedback. The last MAGI adds back only §§911, 931 and 933.
structure OrderedBenefits where
 agi : Int
 excluded911931933 : Nat
 adjustment85c221 : Nat
 excluded137 : Nat
 excluded135 : Nat
 deriving Repr, ToJson, FromJson
def incomes (x : OrderedBenefits) :=
 let a:=x.agi+x.excluded911931933
 let b:=a+x.adjustment85c221+x.excluded137
 (b+x.excluded135,b,a)
theorem three_bases (x : OrderedBenefits) (v : Int × Int × Int) :
 some (incomes x)=some v ↔ v.1-v.2.1=x.excluded135 ∧
 v.2.1-v.2.2=(x.adjustment85c221:Int)+x.excluded137 ∧ v.2.2=x.agi+x.excluded911931933 := by
 rcases v with ⟨a,b,c⟩;simp [incomes];omega

open Norms PersonalCredit
-- A 2025 domestic finalization. HOH, California full-year,
-- one minor, one current W-2, one redemption, no other
-- items, prior benefits or overlapping assistance.
structure PlacedAndPaid where
  placement : Placement
  bond : Education.Bond
  verifiedSeparateUsesAndNoOtherItems : Bool
  deriving Repr,ToJson,FromJson
def firstAmount (x : PlacedAndPaid) :=
 x.placement.ordinaryWages+x.placement.currentT+x.bond.unreportedInterest
def secondWorksheet (x : PlacedAndPaid) (freeInterest : Nat) :=
 { worksheet137 x.placement with magi137:=firstAmount x-freeInterest }
def wagesAndInterest (x : PlacedAndPaid) (interestFree us ca : Nat) :=
 let t:=updatedAdoption x.placement us ca
 let entered:=x.bond.unreportedInterest-interestFree
 let s:=t.income.base
 let c:={s.california.adjustments with treasuryInterest:=entered}
 let e:={s with household:={s.household with taxableInterest:=entered},california:={s.california with adjustments:=c}}
 {t with income:={t.income with base:=e}}
structure ReportedPlacement where
  line9form8815 : Nat
  excludedBond : Nat
  caTreasurySubtraction : Nat
  worksheet137MAGI : Nat
  usExcluded : Nat
  caExcluded : Nat
  finalClaims : PersonalCredit.Application
  deriving Repr,ToJson
def allowPlacement (x : PlacedAndPaid) :=
 x.verifiedSeparateUsesAndNoOtherItems && wellFunded x.placement && x.placement.domesticAtStart &&
   x.bond.seriesEEorIAndPermittedOwner && validBond x.bond &&
   x.bond.birth.year+(fileAdoption false).income.base.household.head.age==2025
def statedPlacement (x : PlacedAndPaid) : Except String ReportedPlacement := do
 if !allowPlacement x then throw "Review final 2025 HOH adoption, age, program, U.S. bond and all expense allocations"
 let m:=firstAmount x
 let i:=Education.exclude x.bond .hoh m
 let b:=secondWorksheet x i
 let u:=exclusion137 b
 let some s:=localBenefits b x.placement.stateTribalConformity
   | throw "Check the specified-date version used in California for tribal determinations"
 let r ← applyAdoption (wagesAndInterest x i u s)
 if r.owner.federal.line.agi+u != (b.magi137:Int) ||
    r.owner.california.worldAGI+s != (x.placement.ordinaryWages+x.placement.currentT:Int) then
   throw "Review the order of adoption and bond exclusions"
 return ⟨m,i,x.bond.unreportedInterest-i,b.magi137,u,s,r⟩

def twoBenefits (birthday : Nat) : PlacedAndPaid :=
 ⟨employerExample 96000,⟨true,⟨1990,6,birthday⟩,⟨2014,7,1⟩,9000,3000,7650,0,0⟩,true⟩
def atBirthday : PlacedAndPaid :=
 let x:=twoBenefits 30
 {x with bond:={x.bond with birth:=⟨1990,7,1⟩}}
def placementTotals (x : PlacedAndPaid) := (statedPlacement x).toOption.map fun v =>
 let y:=v.finalClaims.owner
 (v.line9form8815,v.excludedBond,v.worksheet137MAGI,v.usExcluded,v.caExcluded,
  y.federal.line.agi,y.california.worldAGI,y.federal.line.netTax,y.california.netTax,y.netTax)
end TaxLaw.ExclusionLaw
