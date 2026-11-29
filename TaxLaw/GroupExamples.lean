import TaxLaw.GrowerGroup
namespace TaxLaw.Growers
open Lean
-- first stock link from the parent. Each later holding is an
-- aggregate over predecessors. No consolidation within this group.
structure Chain where
  stock : List Elections.Holding
  members : List Member
  directHoldingsInOrderAllEligibleActualPatronageConfirmed : Bool
  fullYearNonconsolidatedNoSpecialElectionsNoPetroleum : Bool
  deriving Repr, FromJson, ToJson

structure GroupResult where
  taxableBefore : Int
  signedProduction : Int
  wageBase : Nat
  groupAllowance : Nat
  commonDenominator : Nat
  shares : List Part
  deriving DecidableEq, Repr, ToJson

def calculateGroup (c : Chain) : Except String GroupResult :=
  let xs := c.members
  if !c.directHoldingsInOrderAllEligibleActualPatronageConfirmed ||
     !c.fullYearNonconsolidatedNoSpecialElectionsNoPetroleum ||
     c.stock.isEmpty || c.stock.length+1 != xs.length || !c.stock.all majority then
    .error "EAG requires more than 50% of both voting power and value. Reconcile all full-year links, source and NOL adjustments."
  else .ok ⟨earningsSum xs,netSum xs,payments xs,totalDPAD xs,denominator xs,portions xs⟩

theorem included_links (c : Chain) (r : GroupResult) (ok : calculateGroup c = .ok r) :
    c.stock.all majority ∧ c.stock.length+1 = c.members.length ∧
    0 < r.commonDenominator ∧
    (r.shares.map Part.allowanceNumerator).sum = r.commonDenominator*r.groupAllowance := by
  have a := exact_group_deduction c.members
  unfold calculateGroup at ok
  grind

def link (n : Nat) : Elections.Holding := ⟨⟨n,100⟩,⟨n,100⟩⟩
def xyz : Chain :=
  ⟨[link 51,link 51],[⟨50000,15000,0⟩,⟨-20000,-1000,750⟩,⟨0,0,3000⟩],true,true⟩
def increased : Chain :=
  ⟨[link 60],[⟨-100,1000,0⟩,⟨2100,1000,2000⟩],true,true⟩

theorem official_group :
    (calculateGroup xyz).toOption.map GroupResult.groupAllowance = some 1260 ∧
    (portions xyz.members).map Part.allowanceNumerator = [1260*15000,0,0] ∧
    (calculateGroup {xyz with stock := [link 51,link 50]}).toOption = none ∧
    (portions increased.members).map Part.increaseInLossNumerator = [90*2000,0] := by decide +kernel
end TaxLaw.Growers
