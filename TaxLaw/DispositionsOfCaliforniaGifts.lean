import TaxLaw.CaliforniaCorporateRecipients

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Sections
open Charity (stateCorporationProperty)

structure TangibleGiftSale where
  contributed : California.Date
  donorYearEnd : California.Date
  disposition : Option California.Date
  valueOfGift : Nat
  adjustedBasisOfWhole : Nat
  shareDenom : Nat := 1
  shareNumer : Nat := 1
  tangible : Bool := true
  deductible6050LGroupValue : Nat := 0
  traded : Bool := false
  doneeIdentifiedRelated : Bool := false
  unrelatedUse : Bool := false
  deductionAllowed : Nat := 0
  certificate : Signed := ⟨false,false,false,false,false,false⟩
  animalPreservationArt : Bool := false
  recreatesCharacteristics : Bool := false
  hasBodyPart : Bool := false
  preparedOrPaid : Bool := false
  preparationCost : Nat := 0
  deriving Repr, ToJson, FromJson

def donatedTaxidermy (p : TangibleGiftSale) :=
  preservedAnimal p.animalPreservationArt p.animalPreservationArt p.recreatesCharacteristics p.hasBodyPart

def allocatedGiftBasis (p : TangibleGiftSale) :=
  let revised := taxidermyBasis (donatedTaxidermy p && p.contributed.year≥2010) p.preparedOrPaid
    p.preparationCost p.adjustedBasisOfWhole
  (revised*p.shareNumer+p.shareDenom/2)/p.shareDenom

/-- Use civil-day numbers so the last day of the three-year interval
    is the day immediately preceding the third anniversary. -/
def giftedAssetEvent (p : TangibleGiftSale) : Disposed :=
  let lastDay := civilDay (ISO.afterMonths p.contributed 36) - 1
  let day := (p.disposition.map civilDay).getD (lastDay+1)
  ⟨civilDay p.contributed,day,civilDay p.donorYearEnd,lastDay,
    ⟨p.deductionAllowed>0,p.traded,p.deductible6050LGroupValue,day≤lastDay,
      preserves true p.certificate,false⟩,p.tangible,p.doneeIdentifiedRelated,p.unrelatedUse,
     p.deductionAllowed,allocatedGiftBasis p⟩

def donatedPropertyRows (p : TangibleGiftSale) : List Finding :=
  let ok := p.contributed.valid && p.donorYearEnd.valid && p.contributed.stamp≤p.donorYearEnd.stamp &&
    !p.disposition.any (fun day => !day.valid || day.stamp<p.contributed.stamp) &&
    p.shareNumer>0 && p.shareNumer≤p.shareDenom
  let changes := ok && p.contributed.year≥2010
  let a := giftedAssetEvent p
  let cert := p.certificate
  let c := changes && preserves true cert
  let special := changes && applicableProperty a
  let reduced := tangibleGainReduction true a cert
  let restore := special && a.endYear<a.sale && a.sale<a.lastOfPeriod && !c
  let art := changes && donatedTaxidermy p
  let ins := instructionIf
  [ins ok "General value after §24357.1(a) gain reduction, before any specific exception." ++
     amountIf ok (stateCorporationProperty p.valueOfGift a.donorBasis) ++
     reviewIf (!ok) "Verify contribution, fiscal-year end, disposition and allocated basis fraction.",
   amountIf ok a.donorBasis,
   ins (changes && reduced) "Apply gain reduction to tangible personal property under (c).",
   ins (ok && p.tangible && p.unrelatedUse) "Use unrelated to exempt or governmental purpose.",
   ins (special && earlyDisposition a && !c) "Early disposition without statutory certificate.",
   amountIf changes (restoredIncome true a cert),
   amountIf restore p.deductionAllowed,
   amountIf restore a.donorBasis,
   ins changes "Check applicable property and disposition independently.",
   optionalDate (if restore then p.disposition else none),
   ins special "Charitable deduction property, related use identified and allowed deduction exceeds donor basis.",
   ins c "Accept written certification by donee officer under penalty of perjury.",
   ins (c && Sections.description true cert) "Related use and how that use furthered exempt purposes.",
   ins (c && frustrated cert) "Intended use identified and now impossible or infeasible.",
   amountIf (art && p.preparedOrPaid) p.preparationCost,
   ins art "Qualifying taxidermy work of art.",
   ins p.animalPreservationArt "Reproduction or preservation of the animal in whole or part.",
   ins p.recreatesCharacteristics "Recreates a characteristic.",
   ins p.hasBodyPart "Contains part of the dead animal.",
   ins changes "Amendments apply by contribution date from January 1, 2010."]

def museumEventCA (whenSold : California.Date) : TangibleGiftSale :=
  { contributed := ⟨2024,3,1⟩, donorYearEnd := ⟨2024,12,31⟩, disposition := some whenSold,
    valueOfGift := 20000, adjustedBasisOfWhole := 14000, shareNumer := 1, shareDenom := 2,
    doneeIdentifiedRelated := true, deductible6050LGroupValue := 20000, deductionAllowed := 12000 }

def museumRestoreCA (day : California.Date) :=
  let p := museumEventCA day
  restoredIncome true (giftedAssetEvent p) p.certificate

theorem disposition_day_boundaries :
    museumRestoreCA ⟨2024,12,31⟩ = 0 ∧ museumRestoreCA ⟨2025,1,1⟩ = 5000 ∧
    museumRestoreCA ⟨2027,2,27⟩ = 5000 ∧ museumRestoreCA ⟨2027,2,28⟩ = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
