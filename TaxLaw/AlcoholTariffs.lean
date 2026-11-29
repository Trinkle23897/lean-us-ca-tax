import TaxLaw.SettlementDiscount
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
inductive TaxedKind where
 | distillate | beer | quietWine | sparkling | carbonated | cider
 deriving Repr,DecidableEq,ToJson,FromJson

/-- Numbers are legal measurements once all applicable tolerances have
    been resolved. This classification is not a product specification. -/
structure WineStatus where
 abvHundredthsPct : Nat
 effectiveCarbonationMgPer100ml : Nat
 onlyEligibleApplePearFruitAndPrimarySource : Bool
 honeyMeadOrLowGrapeSpecialRule : Bool
 artificiallyCarbonated : Bool
def wineClass (p : WineStatus) : TaxedKind :=
 let low := p.abvHundredthsPct<850 && p.effectiveCarbonationMgPer100ml≤640
 if p.abvHundredthsPct>2400 then .distillate
 else if low && p.abvHundredthsPct≥50 && p.onlyEligibleApplePearFruitAndPrimarySource then .cider
 else if p.effectiveCarbonationMgPer100ml≤392 || (low && p.honeyMeadOrLowGrapeSpecialRule) then .quietWine
 else if p.artificiallyCarbonated then .carbonated else .sparkling
theorem high_alcohol (x : WineStatus) (a : x.abvHundredthsPct>2400) :
   wineClass x=.distillate := by simp [wineClass,a]

inductive Relief where
  | none | domesticEligible | electedImportAssigned
  deriving Repr,DecidableEq,ToJson,FromJson
/-- Rate units are tenths of a cent per proof gallon / wine gallon / barrel.
     Volume expressed as scaled statutory units. -/
def baseRate (alcohol : Nat) : TaxedKind → Nat
 | .distillate => 13500
 | .beer => 18000
 | .quietWine => if alcohol≤1600 then 1070 else if alcohol≤2100 then 1570 else 3150
 | .cider => 226
 | .sparkling => 3400
 | .carbonated => 3300
def scale : TaxedKind → Nat
 | .distillate => 5000
 | .beer => 31
 | _ => 1
def units (kind : TaxedKind) (wineGallons percentBps : Nat) :=
 if kind==.distillate then percentBps*wineGallons else wineGallons
def isWine (k : TaxedKind) := k != .beer && k != .distillate
structure Shipment where
 kind : TaxedKind
 wineGallons : Nat
 alcoholBps : Nat
 domesticBrewerAnnualOutputBarrels : Nat
 reduction : Relief
 statutoryUnitsConsumedBefore : Nat
 deriving Repr,ToJson,FromJson
def countIn (fromQ qty ceiling : Nat) := min qty (ceiling-fromQ)
theorem split_band (p a b bound : Nat) :
  countIn p (a+b) bound = countIn p a bound + countIn (p+a) b bound := by
 unfold countIn; omega
def small (x : Shipment) :=
 x.reduction==.domesticEligible && x.domesticBrewerAnnualOutputBarrels≤2000000
def benefit (x : Shipment) (start qty : Nat) :=
 let used := fun limit => countIn start qty (limit*scale x.kind)
 if x.reduction==.none then 0 else
 match x.kind with
 | .distillate => (10800-160)*used 100000 + 160*used 22230000
 | .beer => 2000*used 6000000 + (if small x then 12500*used 60000 else 0)
 | .cider => 6*used 30000 + 23*used 130000 + 33*used 750000
 | _ => 100*used 30000 + 365*used 130000 + 535*used 750000
theorem unchanged_on_split (x : Shipment) (s a b : Nat) :
  benefit x s (a+b) = benefit x s a + benefit x (s+a) b := by
 unfold benefit
 cases x.kind <;> simp only [split_band,Nat.mul_add] <;> split <;> grind
def unitQty (x : Shipment) := units x.kind x.wineGallons x.alcoholBps
def original (x : Shipment) := baseRate x.alcoholBps x.kind*unitQty x
def discount (x : Shipment) := benefit x (x.statutoryUnitsConsumedBefore*scale x.kind) (unitQty x)
def netCharge (x : Shipment) := (original x-discount x,10*scale x.kind)
def sourceRate (gate : TaxedKind → Bool) := direct (fun p : Shipment => gate p.kind) netCharge
def specialCredit (finalPG flavorEligiblePG wineEligiblePG wineRateMilli : Nat) :=
 ((13500-wineRateMilli)*wineEligiblePG*40 + 13500*(min (40*flavorEligiblePG) finalPG),400)
def spirits : Article "US:5001" :=
  ⟨sourceRate (· == .distillate)⟩
def equivalence : Article "US:5002" :=
  ⟨onFacts (fun p : Nat × Nat =>
    let (wineGallons,alcoholBps) := p
    (units .distillate wineGallons alcoholBps,scale .distillate))⟩
def mixtureCredit : Article "US:5010" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat => specialCredit q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
def wineRates : Article "US:5041" :=
  ⟨sourceRate isWine⟩
def beerRates : Article "US:5051" :=
  ⟨sourceRate (· == .beer)⟩
def beerDefinition : Article "US:5052" :=
  ⟨onFacts (fun p : Nat × Bool × Bool =>
   let (abvBps,listedFermentedBeverageAndQualifyingBasis,distillingContext) := p
   abvBps≥50 && listedFermentedBeverageAndQualifyingBasis && !distillingContext)⟩
end TaxLaw.DrinkTaxes
