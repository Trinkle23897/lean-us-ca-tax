import TaxLaw.CheckCorporateTransferShares

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive SeriesMember where
  | ordinary | auctioneerRetailer | claimingRace | exempt6282or6283 | incidentalNonsellingTradeIn
  deriving Repr, ToJson, FromJson, DecidableEq

/-- The series runs through the sale under examination. All locations,
    including foreign locations, and retail and resale activity count.
    Scope and character require evidence of actual operations. -/
structure ActivitySeries where
  precedingTwelveMonthsThroughSale : List SeriesMember
  extentByFrequencyOrDollarVolume : Bool
  characterByTypeValueAndOperations : Bool
  deriving Repr, ToJson, FromJson

def seriesPermit (a : ActivitySeries) :=
  3 ≤ a.precedingTwelveMonthsThroughSale.count .ordinary &&
    a.extentByFrequencyOrDollarVolume && a.characterByTypeValueAndOperations

def SufficientSeries (a : ActivitySeries) :=
  a.characterByTypeValueAndOperations ∧ a.extentByFrequencyOrDollarVolume ∧
    2 < (a.precedingTwelveMonthsThroughSale.filter (· == .ordinary)).length

theorem third_counted_sale (a : ActivitySeries) : seriesPermit a ↔ SufficientSeries a := by
  have count (ls : List SeriesMember) : ls.count .ordinary = (ls.filter (· == .ordinary)).length := by
    induction ls with
    | nil => rfl
    | cons k rest ih => cases k <;> simp [ih]
  simp only [seriesPermit,SufficientSeries,count,Bool.and_eq_true,decide_eq_true_eq]
  grind

/-- Regulation 1595(e). The existing permit for hay does not
    disqualify unrelated dispositions of equipment in its production. -/
structure WithoutHay where
  substantialSalesInTwelveMonths : Nat
  substantialNumberOfSmallSalesInTwelveMonths : Bool
  heldOrUsedInOtherActivityRequiringPermitHereOrIfHere : Bool
  deriving Repr, ToJson, FromJson

def anotherPermit (a : WithoutHay) :=
  a.substantialSalesInTwelveMonths ≥ 3 || a.substantialNumberOfSmallSalesInTwelveMonths ||
    a.heldOrUsedInOtherActivityRequiringPermitHereOrIfHere

def ProducerException (a : WithoutHay) :=
  a.substantialSalesInTwelveMonths ≤ 2 ∧ ¬a.heldOrUsedInOtherActivityRequiringPermitHereOrIfHere ∧
   ¬a.substantialNumberOfSmallSalesInTwelveMonths

theorem nonhay_activities (a : WithoutHay) : ¬anotherPermit a ↔ ProducerException a := by
  simp [anotherPermit,ProducerException]
  grind

structure TransferredItem where
  property : Transport.Asset
  heldOrUsedInPermitActivityHereOrIfHere : Bool
  otherBusinessProperty : Bool
  series : ActivitySeries
  producerOfHay : Bool
  itemIsHay : Bool
  seriesExcludingHay : WithoutHay
  includedInBusinessTransfer : Option BusinessTransfer
  deriving Repr, ToJson, FromJson

def intactTransfer (p : AssetPool) (x : TransferredItem) :=
  x.includedInBusinessTransfer.any (fun q => Transport.intact (isReorganization p q))

def IntactAt (p : AssetPool) (x : TransferredItem) :=
  ∃ q, x.includedInBusinessTransfer = some q ∧ Substantial p q

theorem transfer_with_same_owners (p : AssetPool) (x : TransferredItem) :
    intactTransfer p x ↔ IntactAt p x := by
  cases h : x.includedInBusinessTransfer <;> simp [intactTransfer,IntactAt,h,unchanged_eighty_percent]

def grounds (x : TransferredItem) : Leases.Occasional :=
  ⟨x.heldOrUsedInPermitActivityHereOrIfHere, seriesPermit x.series,
   if x.heldOrUsedInPermitActivityHereOrIfHere then
     x.includedInBusinessTransfer.map (isReorganization .permit) else none,
   x.producerOfHay && !x.itemIsHay, anotherPermit x.seriesExcludingHay⟩

def IsolatedSale (x : TransferredItem) :=
  ¬x.heldOrUsedInPermitActivityHereOrIfHere ∧ ¬SufficientSeries x.series

def PermitTransfer (x : TransferredItem) :=
  x.heldOrUsedInPermitActivityHereOrIfHere ∧ IntactAt .permit x

def OccasionalGrounds (x : TransferredItem) :=
  IsolatedSale x ∨ PermitTransfer x ∨
  (x.producerOfHay ∧ ¬x.itemIsHay ∧ ProducerException x.seriesExcludingHay)

theorem all_three_occasional_grounds (x : TransferredItem) :
    Leases.occasional (grounds x) ↔ OccasionalGrounds x := by
  cases h : x.includedInBusinessTransfer <;> cases k : x.heldOrUsedInPermitActivityHereOrIfHere <;>
    simp [grounds,Leases.occasional,Leases.isolated,OccasionalGrounds,IsolatedSale,PermitTransfer,
          IntactAt,h,k,←third_counted_sale,←nonhay_activities,unchanged_eighty_percent] <;> grind

def exemptReorganization (x : TransferredItem) :=
  (x.heldOrUsedInPermitActivityHereOrIfHere || x.otherBusinessProperty) &&
    x.includedInBusinessTransfer.any (fun q => Transport.qualifyingTransfer x.property
      (isReorganization .worldwide q))

def SpecialConveyance (x : TransferredItem) :=
  (x.otherBusinessProperty ∨ x.heldOrUsedInPermitActivityHereOrIfHere) ∧
    (Transport.craft x.property ∨ Transport.registered x.property ∨ Transport.identified x.property) ∧
    IntactAt .worldwide x

theorem all_business_property_including_nonpermit (x : TransferredItem) :
    exemptReorganization x ↔ SpecialConveyance x := by
  cases h : x.includedInBusinessTransfer <;>
    simp [exemptReorganization,Transport.qualifyingTransfer,SpecialConveyance,IntactAt,h,
      unchanged_eighty_percent] <;> grind

structure TaxRelief where
  occasional6006point5 : Bool
  bothTaxesExempt6367 : Bool
  bothTaxesExempt6281 : Bool
  deriving Repr, ToJson, DecidableEq

def usableInventory (x : TransferredItem) :=
  x.includedInBusinessTransfer.all (fun q =>
    normalizedShares q &&
    (!x.heldOrUsedInPermitActivityHereOrIfHere || q.permitActivities.transferred > 0) &&
    (!x.otherBusinessProperty || q.otherBusiness.transferred > 0))

def reliefForTransfer (x : TransferredItem) : Option TaxRelief :=
  if usableInventory x then
    some ⟨Leases.occasional (grounds x),Leases.section6367 x.property (grounds x),exemptReorganization x⟩
  else none

def SaleAndUseRelief (x : TransferredItem) (r : TaxRelief) :=
  usableInventory x ∧
   (r.occasional6006point5 ↔ OccasionalGrounds x) ∧
   (r.bothTaxesExempt6367 ↔ OccasionalGrounds x ∧ ¬Transport.registered x.property ∧
     ¬Transport.identified x.property ∧ ¬Transport.trailer x.property ∧ ¬Transport.craft x.property) ∧
   (r.bothTaxesExempt6281 ↔ SpecialConveyance x)

theorem occasional_and_specific_exemptions (x : TransferredItem) (r : TaxRelief) :
    reliefForTransfer x = some r ↔ SaleAndUseRelief x r := by
  rcases r with ⟨a,b,c⟩
  simp [reliefForTransfer,SaleAndUseRelief,Leases.section6367,Transport.listed,Transport.land,
     ←all_three_occasional_grounds,←all_business_property_including_nonpermit]
  grind

def unbrokenSale : ActivitySeries := ⟨[.ordinary],true,true⟩
def initialTransfer : TransferredItem :=
  ⟨.other,true,false,unbrokenSale,false,false,⟨1,false,true⟩,some matchedStock⟩
def boatTransfer : TransferredItem :=
  {initialTransfer with
   property := .vessel true
   includedInBusinessTransfer := some {matchedStock with otherBusiness := ⟨100,80⟩}}

def inventoryGap := "Aggregate worldwide property, amount conveyed and matched ultimate ownership units"
def occasionalGain := established inventoryGap occasional_and_specific_exemptions initialTransfer
def continuedOwnership := established inventoryGap occasional_and_specific_exemptions boatTransfer

theorem trailer_alone_excluded_and_special_relief_preserved :
    reliefForTransfer boatTransfer = some ⟨true,false,true⟩ ∧
    reliefForTransfer {boatTransfer with property := .vehicle false false true} = some ⟨true,false,false⟩ ∧
    reliefForTransfer initialTransfer = some ⟨true,true,false⟩ ∧
    reliefForTransfer {initialTransfer with property := .vessel true} = some ⟨true,false,false⟩ := by
  decide +kernel

theorem hay_license_alone :
    let x := {initialTransfer with producerOfHay := true, includedInBusinessTransfer := none}
    reliefForTransfer {x with seriesExcludingHay := ⟨1,false,false⟩} = some ⟨true,true,false⟩ ∧
    reliefForTransfer {x with seriesExcludingHay := ⟨1,false,true⟩} = some ⟨false,false,false⟩ := by decide +kernel

end TaxLaw.CheckCorporate
