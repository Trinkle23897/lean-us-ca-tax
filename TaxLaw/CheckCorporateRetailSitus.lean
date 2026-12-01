import TaxLaw.CheckCorporateRetailDefinitions

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive Infrastructure where
  | telephoneOrTelegraphLine | electricTransmissionOrDistribution
  | supportPoleTowerOrContainingConduit | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Goods where
  nature : GoodsLaw.Object
  leasedFixture : Bool
  breachOrTerminationRemovalRight : Bool
  sameLessorOfRealty : Bool
  infrastructure : Infrastructure
  deriving Repr, ToJson, FromJson

def removable (g : Goods) :=
  g.leasedFixture && g.breachOrTerminationRemovalRight && !g.sameLessorOfRealty

def Fixture (g : Goods) := g.leasedFixture ∧ ¬g.sameLessorOfRealty ∧ g.breachOrTerminationRemovalRight

def tpp (g : Goods) :=
  g.infrastructure == .other && (GoodsLaw.tangible g.nature || removable g)

def Physical (g : Goods) :=
  (Fixture g ∨ (g.nature.personalProperty ∧ ∃ s, s ∈ g.nature.perceptible)) ∧
  g.infrastructure ≠ .telephoneOrTelegraphLine ∧ g.infrastructure ≠ .electricTransmissionOrDistribution ∧
  g.infrastructure ≠ .supportPoleTowerOrContainingConduit

theorem fixtures_and_lines (g : Goods) : tpp g ↔ Physical g := by
  have sense := (GoodsLaw.by_sense g.nature _).mp rfl
  unfold GoodsLaw.Identifies at sense
  cases h : g.infrastructure <;> simp [tpp,removable,Physical,Fixture,sense,h]
  grind

def classifyGoods (g : Goods) : Outcome Bool := .ordinary (tpp g)
def LawGoods (g : Goods) := Determination True False (GoodsLaw.Identifies (Physical g))

theorem property_class (g : Goods) (y : Outcome Bool) :
    classifyGoods g = y ↔ LawGoods g y := by
  have yes := fixtures_and_lines g
  unfold classifyGoods LawGoods
  cases y <;> simp [Determination,GoodsLaw.Identifies,←yes]
  grind

def fixedInBuilding : Goods := ⟨⟨false,[.touched]⟩,true,true,false,.other⟩
def leasedFixture : Rule := rule LawGoods classifyGoods property_class fixedInBuilding
def utilityLine : Rule := rule LawGoods classifyGoods property_class
  {fixedInBuilding with infrastructure := .electricTransmissionOrDistribution}

def volume : Goods := ⟨book,false,false,false,.other⟩

structure PlaceOfAct where
  goods : Goods
  propertyAtTimeOfAct : Option String
  inStateAtTimeOfAct : GoodsLaw.Place
  deriving Repr, ToJson, FromJson

structure Site where
  placeOfSaleOrPurchase : String
  inCalifornia : Bool
  deriving Repr, ToJson, DecidableEq

def siteGap := "Physical location when the legally operative sale or purchase occurs"

def situs (d : PlaceOfAct) : Outcome Site :=
  if !tpp d.goods then .outside
  else match d.propertyAtTimeOfAct with
    | some site => .ordinary ⟨site,GoodsLaw.inState d.inStateAtTimeOfAct⟩
    | none => .needs siteGap

def LawSite (d : PlaceOfAct) (y : Outcome Site) :=
  (¬ Physical d.goods ∧ y = .outside) ∨
    (Physical d.goods ∧
       ((d.propertyAtTimeOfAct = none ∧ y = .needs siteGap) ∨
         ∃ s, d.propertyAtTimeOfAct = some s ∧
          y = .ordinary ⟨s,d.inStateAtTimeOfAct.insideExteriorLimits⟩))

theorem location_of_goods (x : PlaceOfAct) (v : Outcome Site) :
    situs x = v ↔ LawSite x v := by
  simp only [LawSite,←fixtures_and_lines]
  unfold situs
  cases tpp x.goods <;> cases x.propertyAtTimeOfAct <;> simp [GoodsLaw.inState,eq_comm]

def saleLocation : Rule := rule LawSite situs location_of_goods ⟨volume,some "Sacramento",⟨true,false⟩⟩

end TaxLaw.CheckCorporate
