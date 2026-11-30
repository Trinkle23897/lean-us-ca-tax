import TaxLaw.FirstSaleOfTruck
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SpecialExcise

structure Sale4051 where
 facts : DispositionFacts
 date : California.Date
 listedHighwayArticle : Bool
 grossWeight : Nat
 combinedWeight : Nat
 design : VehicleDesign
 tiresSoldAndSubjectTo4051 : List TireDisposition
 deriving Repr, ToJson, FromJson

def within4051 (x : Sale4051) :=
 x.date.valid && x.date.stamp < 20281001 && x.listedHighwayArticle && (payer4052 x.facts).isSome

def lightOrSpecial (x : Sale4051) :=
 !weighs x.grossWeight x.combinedWeight x.facts.article || taxFreeArticle x.design

/-- One unit is 1/10000 cent. Keep credits separate from the gross
tax. The §4071 input is the taxed disposition of each connected tire,
even when that occurred at the manufacturer's prior outlet delivery. -/
structure TruckCharge where
 liable : Obligor
 basisHundredthsOfCent : Nat
 retailGrossUnits : Nat
 manufacturerCreditUnits : Nat
 payableUnits : Nat
 excessCreditUnits : Nat
 deriving Repr, DecidableEq, ToJson

def tireCredit (x : Sale4051) :=
 (x.tiresSoldAndSubjectTo4051.map currentTireTax).sum * 10

def taxAndCredit (x : Sale4051) (o : Obligor) : TruckCharge :=
 let amount := price100 x.facts o
 let excise := 12 * amount
 let credit := tireCredit x
 ⟨o,amount,excise,credit,excise-credit,credit-excise⟩

def saleTax (x : Sale4051) : Option TruckCharge :=
 if within4051 x && !lightOrSpecial x then (payer4052 x.facts).map (taxAndCredit x) else none

theorem first_retail_tax (x : Sale4051) (v : Option TruckCharge) :
 some (saleTax x) = some v ↔
   (if x.date.valid ∧ x.date.stamp < 20281001 ∧ x.listedHighwayArticle ∧
       weighs x.grossWeight x.combinedWeight x.facts.article ∧ ¬taxFreeArticle x.design
    then v = (payer4052 x.facts).map (taxAndCredit x)
    else v=none) := by
 cases h : payer4052 x.facts <;> simp [saleTax,within4051,lightOrSpecial,h] <;> grind

theorem credit_exactly_once (x : Sale4051) (v : TruckCharge) (h : saleTax x=some v) :
    v.payableUnits + v.manufacturerCreditUnits = 12*v.basisHundredthsOfCent + v.excessCreditUnits ∧
    (v.payableUnits=0 ∨ v.excessCreditUnits=0) := by
 unfold saleTax at h
 split at h
 · cases a : payer4052 x.facts <;> simp [a] at h
   subst v
   simp only [taxAndCredit];omega
 · contradiction

def equippedTruck (weight : Nat) : Sale4051 :=
 ⟨directTruckSale,⟨2025,7,1⟩,true,weight,80000,.ordinary,
   List.replicate 2 (singleWide true) ++ List.replicate 4 (singleWide false)⟩

structure PartInstallation where
 installed : California.Date
 byOrForOwnerLesseeOperator : Bool
 part : Equipment
 replacement : Bool
 partCents : Nat
 installationCents : Nat
 deriving Repr, ToJson, FromJson

structure Installing where
 containsArticleTaxable4051a : Bool
 firstPlacedInService : California.Date
 sameVehicle : List PartInstallation
 thresholdCentsUnderRegulations : Nat := 100000
 deriving Repr, ToJson, FromJson

def installedInTime (x : Installing) (a : PartInstallation) :=
 a.byOrForOwnerLesseeOperator && x.firstPlacedInService.valid && a.installed.valid &&
 x.firstPlacedInService.stamp ≤ a.installed.stamp &&
 a.installed.stamp ≤ (Procedure.months x.firstPlacedInService 6).stamp &&
 a.installed.stamp < 20281001

def accessoryCost (x : Installing) (a : PartInstallation) :=
 if installedInTime x a && !a.replacement && !deviceExcluded a.part
   then a.partCents+a.installationCents else 0

def aggregateParts (x : Installing) := (x.sameVehicle.map (accessoryCost x)).sum

/-- Positive figures identify the total after aggregation, including
earlier installations. Installing-business owners are secondarily
liable on taxable work. Amounts are in hundredths of a cent. -/
def accessories (x : Installing) : Nat × Bool :=
 if x.containsArticleTaxable4051a && aggregateParts x > x.thresholdCentsUnderRegulations
 then (aggregateParts x * 12,true) else (0,false)

theorem threshold_applies_to_all (x : Installing) (v : Nat × Bool) :
 some (accessories x) = some v ↔
    (v.2 ↔ x.containsArticleTaxable4051a ∧ aggregateParts x > x.thresholdCentsUnderRegulations) ∧
    v.1 = (if v.2 then 12 * aggregateParts x else 0) := by
 cases v
 simp [accessories,Nat.mul_comm];grind

def partsAfterSale (lastDay moreCents : Nat) : Installing :=
 ⟨true,⟨2025,1,10⟩,
   [⟨⟨2025,2,1⟩,true,.ordinary,false,35000,5000⟩,
    ⟨⟨2025,7,lastDay⟩,true,.ordinary,false,55000,5000+moreCents⟩],100000⟩
end TaxLaw.RetailTransactionsLaw
