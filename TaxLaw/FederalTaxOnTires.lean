import TaxLaw.ArticlesFreeOfTruckTax
namespace TaxLaw.RetailTransactionsLaw
open Lean
/-! Use thousandths of a cent to retain the §4071 half rate.
An event is a manufacturer's, producer's or importer's disposition.
Amounts under other provisions, such as the general tax-free sales
and refund rules, are accounted for separately. -/
structure TireSpecs where
 highwayVehicleOrUsedWithOne : Bool
 exclusivelyFor4053point8 : Bool
 anyRubberIncludingSyntheticOrSubstitute : Bool
 markedForHighwayUnderFederalRegulations : Bool
 pneumaticWithAlternatingCordsSubstantiallyBelow90 : Bool
 replacesDualFitment : Bool
 designedForSteering : Bool
 sectionWidthMilliInches : Nat
 maximumRatedLoadPounds : Nat
 deriving Repr, ToJson, FromJson

def taxableTire (s : TireSpecs) :=
 s.highwayVehicleOrUsedWithOne && !s.exclusivelyFor4053point8 &&
 s.anyRubberIncludingSyntheticOrSubstitute && s.markedForHighwayUnderFederalRegulations

def superSingle (s : TireSpecs) :=
 s.replacesDualFitment && !s.designedForSteering && s.sectionWidthMilliInches > 13000

def tireClass (x : TireSpecs) : Bool × Bool × Bool :=
 (taxableTire x,x.pneumaticWithAlternatingCordsSubstantiallyBelow90,superSingle x)

theorem highway_bias_and_single (s : TireSpecs) (b : Bool × Bool × Bool) :
 some (tireClass s) = some b ↔
   (b.1 ↔ s.highwayVehicleOrUsedWithOne ∧ s.anyRubberIncludingSyntheticOrSubstitute ∧
      s.markedForHighwayUnderFederalRegulations ∧ ¬s.exclusivelyFor4053point8) ∧
   b.2.1 = s.pneumaticWithAlternatingCordsSubstantiallyBelow90 ∧
   (b.2.2 ↔ s.replacesDualFitment ∧ s.sectionWidthMilliInches>13000 ∧ ¬s.designedForSteering) := by
 obtain ⟨a,d,c⟩ := b
 simp [tireClass,taxableTire,superSingle];grind

inductive TireEvent where
 | sale (alreadyTaxedAtOutlet : Bool)
 | deliverToOwnRetailOutlet (alreadyTaxedOnSale : Bool)
 | saleByImporterOfEquippedArticle (busChassisOrBody taxedAtOutlet : Bool)
 | other
 deriving Repr, ToJson, FromJson

def tireDisposition : TireEvent → Bool
 | .sale paid | .deliverToOwnRetailOutlet paid => !paid
 | .saleByImporterOfEquippedArticle bus paid => !(bus || paid)
 | .other => false

inductive BuyerAgency where
 | defense | coastGuard | other
 deriving Repr, ToJson, FromJson, DecidableEq

structure TireDisposition where
 spec : TireSpecs
 event : TireEvent
 date : California.Date
 service : BuyerAgency
 soldForExclusiveUse : Bool
 deriving Repr, ToJson, FromJson

def exclusiveService (d : TireDisposition) := d.service != .other && d.soldForExclusiveUse

theorem military_tires (d : TireDisposition) (v : Bool) :
 some (exclusiveService d) = some v ↔
    (v ↔ (d.service = .defense ∨ d.service = .coastGuard) ∧ d.soldForExclusiveUse) := by
 cases h : d.service <;> simp [exclusiveService,h] <;> grind

def coveredTire (d : TireDisposition) :=
 taxableTire d.spec && tireDisposition d.event && d.date.valid && d.date.stamp < 20281001

def taxableBlocks (d : TireDisposition) := (d.spec.maximumRatedLoadPounds-3500)/10

def reducedTire (s : TireSpecs) :=
 SpecialExcise.halfRate ⟨taxableTire s,false,s.pneumaticWithAlternatingCordsSubstantiallyBelow90,
                            superSingle s,s.maximumRatedLoadPounds⟩

/-- Interpret "each 10 pounds" as whole blocks, as illustrated in
IRB 2016-16's proposed §48.4071-1(b). Exactly divisible weights
avoid dependence on this rounding interpretation. -/
def currentTireTax (d : TireDisposition) : Nat :=
 if coveredTire d && !exclusiveService d then taxableBlocks d * (if reducedTire d.spec then 4725 else 9450)
 else 0

theorem manufacturers_tire_tax (d : TireDisposition) (v : Nat) :
 some (currentTireTax d) = some v ↔
   (if coveredTire d ∧ ¬exclusiveService d then
     v = ((d.spec.maximumRatedLoadPounds-3500)/10) *
      (if d.spec.pneumaticWithAlternatingCordsSubstantiallyBelow90 ∨ superSingle d.spec then 4725 else 9450)
    else v=0) := by
 simp [currentTireTax,taxableBlocks,reducedTire,SpecialExcise.halfRate];grind

theorem one_imposition_only (x : TireDisposition) :
 currentTireTax {x with event:= .sale true}=0 ∧
 currentTireTax {x with event:= .deliverToOwnRetailOutlet true}=0 ∧
 currentTireTax {x with event:= .saleByImporterOfEquippedArticle true false}=0 := by
 simp [currentTireTax,coveredTire,tireDisposition]

def singleWide (steering : Bool) : TireDisposition :=
 ⟨⟨true,false,true,true,false,true,steering,13500,5500⟩,.sale false,⟨2025,6,1⟩,.other,false⟩
end TaxLaw.RetailTransactionsLaw
