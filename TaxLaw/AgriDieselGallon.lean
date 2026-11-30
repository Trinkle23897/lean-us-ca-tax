import TaxLaw.ElectricityBonusTerms
import TaxLaw.FuelCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive DieselType where
  | virginOilEster | animalFatEster | biodiesel | biomassRenewable | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive FuelBuyerUse where
  | mixBusiness | burnBusiness | retailToTank | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive OldDieselCredit where
  | mixture | retail | smallProducer
  deriving Repr, DecidableEq, ToJson, FromJson

-- Recapture belongs to the person diverting the fuel. A producer and
-- a downstream blender may therefore report different liabilities.
structure FuelDiversion where
  claimed : OldDieselCredit
  rateClaimedCents : Nat
  gallons : Nat
  separated : Bool
  mixed : Bool
  nonfuel : Bool
  outsideSmallProducerUses : Bool
  deriving Repr, ToJson, FromJson

def dieselDiversion (x : FuelDiversion) :=
  match x.claimed with
  | .mixture => x.separated || x.nonfuel
  | .retail => x.mixed || x.nonfuel
  | .smallProducer => x.outsideSmallProducerUses

def diversionCents (x : FuelDiversion) :=
  if dieselDiversion x then
    x.gallons * (if x.claimed == .smallProducer then 10 else x.rateClaimedCents) else 0

structure ProducerLimits where
  peakAnnualCapacity : Nat
  gallonsTakenBeforeLot : Nat
  deriving Repr, ToJson, FromJson

/-- Annual limits apply at both entity and owner levels. Record an
    individually allocable, disjoint sale lot after §40A(e)(4). -/
structure AgriDieselSale where
  onDate : Date
  gallonCount : Nat
  kind : DieselType
  excludes40And40B : Bool
  epaRegistered : Bool
  applicableASTM : Bool
  coprocessedWithNonbiomass : Bool
  producerRegistered : Bool
  producedHere : Bool
  toBeUsedHere : Bool
  northAmericanInputsOnly : Bool
  selfUse : Bool
  purpose : FuelBuyerUse
  casualOffFarm : Bool
  group : ProducerLimits
  owner : Option ProducerLimits
  benefit6426or6427Cents : Nat
  patrons : AgriculturalCooperative
  diversionThisYear : Option FuelDiversion
  allocationGroupingUsesAndRateConfirmed : Bool
  deriving Repr, ToJson, FromJson

def agriDiesel (x : AgriDieselSale) :=
  x.kind == .virginOilEster || x.kind == .animalFatEster
def bioRequirements (x : AgriDieselSale) :=
  x.kind != .other && x.epaRegistered && x.applicableASTM && x.excludes40And40B &&
    (x.kind != .biomassRenewable || !x.coprocessedWithNonbiomass)
def volumeBefore (x : AgriDieselSale) :=
  max x.group.gallonsTakenBeforeLot (x.owner.map ProducerLimits.gallonsTakenBeforeLot |>.getD 0)
def capacityGroup (x : AgriDieselSale) :=
  max x.group.peakAnnualCapacity (x.owner.map ProducerLimits.peakAnnualCapacity |>.getD 0)
def qualifiedUse (x : AgriDieselSale) :=
  x.purpose != .other && (x.purpose != .mixBusiness || !x.casualOffFarm)
def agriBatch (x : AgriDieselSale) : Production.Batch :=
  let eligible := agriDiesel x && bioRequirements x && x.producerRegistered &&
    (x.producedHere || x.toBeUsedHere) && qualifiedUse x
  ⟨x.onDate,x.gallonCount,eligible,capacityGroup x,volumeBefore x,x.northAmericanInputsOnly,
   false,false,false,0,x.allocationGroupingUsesAndRateConfirmed⟩
def agriKnown (x : AgriDieselSale) :=
  x.allocationGroupingUsesAndRateConfirmed && x.onDate.valid && volumeBefore x ≤ 15000000
def countedGallons (x : AgriDieselSale) :=
  if agriKnown x && x.onDate.valid2025 && Production.perGallon (agriBatch x) > 0
  then min x.gallonCount (15000000-volumeBefore x) else 0
def farmCents (x : AgriDieselSale) :=
  countedGallons x * Production.perGallon (agriBatch x) - x.benefit6426or6427Cents

theorem volume_never_exceeds_both (x : AgriDieselSale) (known : agriKnown x) :
    countedGallons x + volumeBefore x ≤ 15000000 ∧ countedGallons x ≤ x.gallonCount := by
  simp [agriKnown] at known
  unfold countedGallons
  split <;> omega

def ordinaryCoop : AgriculturalCooperative :=
  ⟨false,0,false,0,⟨2026,9,15⟩,none,0,0⟩

def julyAgri (july domestic : Bool) : AgriDieselSale :=
  let d := if july then Date.mk 2025 7 1 else Date.mk 2025 6 30
  ⟨d,50000,.virginOilEster,true,true,true,false,true,true,true,domestic,false,.mixBusiness,false,
    ⟨60000000,14950000⟩,some ⟨42000000,14990000⟩,0,ordinaryCoop,none,true⟩

theorem adjusted_july_rate_and_two_caps :
    farmCents (julyAgri false false) = 100000 ∧ farmCents (julyAgri true false) = 0 ∧
    farmCents (julyAgri true true) = 200000 ∧
    farmCents {(julyAgri true true) with owner := some ⟨60000001,0⟩} = 0 ∧
    diversionCents ⟨.smallProducer,20,100,false,false,false,true⟩ = 1000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
