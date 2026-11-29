import TaxLaw.TradeSource
namespace TaxLaw.International
open Lean SourceReading Markets

inductive Mixed where
  | mixedServices (verifiedUSAttribution : Fraction)
  | madeInventory (verifiedProductionUS : Fraction)
  | fromPossession (prescribedShare : Fraction)
  | transport (beginsUS endsUS personal posRoute vessel nonresidentAlien : Bool)
  | spaceOcean (usPerson : Bool)
  | internationalTransmission (usPerson : Bool) (domesticOfficeDollars : Nat)
  deriving Repr, ToJson, FromJson
def mixedSource (gross : Nat) (item : Mixed) : Option Divided :=
  let half := divide gross ((gross+1)/2)
  match item with
  | .mixedServices p | .madeInventory p | .fromPossession p =>
      if p.valid then some (divide gross (weight gross p)) else none
  | .transport a b personal possession ship nra =>
      if a == b then some (wholly a gross)
      else if personal && !possession && !(ship && nra) then none
      else some half
  | .spaceOcean domestic => some (wholly domestic gross)
  | .internationalTransmission citizen office =>
      if office > gross then none else
      if citizen then some half else some (divide gross office)
def crossBorder : Article "US:863" :=
  ⟨direct (fun x : Nat × Mixed => (mixedSource x.1 x.2).isSome)
     (fun x => mixedSource x.1 x.2)⟩

inductive Seller865 where
  | citizenOrResident (foreignHome : Bool)
  | nonresidentAlien (domesticHome : Bool)
  | corporationTrustEstate (usPerson : Bool)
  deriving Repr, ToJson, FromJson
def paidTen (gain foreignPaid : Nat) := decide (10*foreignPaid ≥ gain)
def forSales (g tax : Nat) (exceptionPuertoRicoStock : Bool) : Seller865 → Bool
  | .citizenOrResident abroad => !abroad || (!paidTen g tax && !exceptionPuertoRicoStock)
  | .nonresidentAlien here | .corporationTrustEstate here => here
theorem alien_location (a t : Nat) (here pr : Bool) :
    forSales a t pr (.nonresidentAlien here) = here ∧
    (forSales a t false (.citizenOrResident true) = false ↔ 10*t ≥ a) := by
  simp [forSales,paidTen]

inductive Class865 where
  | ordinary
  | affiliateStock (activeAndSoldThere : Bool) (priorThreeYears : Fraction)
  | inventory (usSoftwood foreignUseAndForeignOfficeMaterial : Bool) (inventoryUS : Fraction)
  | tangibleDepreciated (inventoryUS : Fraction)
  | intangible (contingentGoodwillOrRoyalty : Option Bool)
  deriving Repr, ToJson, FromJson
structure OnSale where
  seller : Seller865
  gain : Nat
  foreignIncomeTaxPaid : Nat
  validatedPuertoRicoStockException : Bool
  attributableUSOffice : Bool
  attributableForeignOffice : Bool
  exportCorporationTest971 : Bool
  kind : Class865
  adjustments : Nat
  depreciationUS : Nat
  effectiveTreatyElectionOrPossessionLiquidation : Bool
  deriving Repr, ToJson, FromJson
def usSeller (v : OnSale) :=
  forSales v.gain v.foreignIncomeTaxPaid v.validatedPuertoRicoStockException v.seller
def officePriority (v : OnSale) :=
  !usSeller v && v.attributableUSOffice && !v.exportCorporationTest971 &&
  match v.kind with
  | .inventory _ exception _ => !exception
  | _ => true
def ordinaryUS (v : OnSale) (amount : Nat) :=
  if usSeller v && !(v.attributableForeignOffice && paidTen v.gain v.foreignIncomeTaxPaid)
  then amount else 0

def incomeUS (x : OnSale) :=
  let g := x.gain
  let recovery := min x.adjustments g
  let d := if recovery == 0 then 0 else scaled recovery x.depreciationUS x.adjustments
  if officePriority x then g else
  match x.kind with
  | .ordinary => ordinaryUS x g
  | .affiliateStock a f =>
    if usSeller x && a && 2*f.owned > f.total then 0 else ordinaryUS x g
  | .inventory timber _ p => if timber then g else weight g p
  | .tangibleDepreciated p => d+weight (g-recovery) p
  | .intangible followsUseOrOrigin =>
     d+(match followsUseOrOrigin with
         | none => ordinaryUS x (g-recovery)
         | some k => if k then g-recovery else 0)
def validPersonalSale (x : OnSale) :=
  x.depreciationUS ≤ x.adjustments && !(x.attributableUSOffice && x.attributableForeignOffice) &&
  match x.kind with
  | .ordinary => x.adjustments == 0
  | .affiliateStock _ f | .inventory _ _ f => f.valid && x.adjustments == 0
  | .tangibleDepreciated p => p.valid && x.adjustments > 0
  | .intangible _ => true
def saleSource (x : OnSale) :=
  if x.effectiveTreatyElectionOrPossessionLiquidation then wholly false x.gain
  else divide x.gain (incomeUS x)
def sourcedSale : Article "US:865" :=
  ⟨checked validPersonalSale OnSale.effectiveTreatyElectionOrPossessionLiquidation
    (fun x => divide x.gain (incomeUS x)) (fun x => wholly false x.gain) saleSource (fun _ _ => rfl)⟩
theorem fixed_office (x : OnSale) (h : officePriority x)
    (n : x.effectiveTreatyElectionOrPossessionLiquidation = false) :
    (saleSource x).domestic = x.gain := by simp [saleSource,n,incomeUS,h,divide]
end TaxLaw.International
