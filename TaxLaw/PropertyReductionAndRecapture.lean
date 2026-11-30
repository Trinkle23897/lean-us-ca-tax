import TaxLaw.CorporateGiftLimitsAndRecipients
import TaxLaw.SchoolEquipmentAndTickets
import TaxLaw.SharedAuthorities

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity
open California (Date)

structure PropertyUse where
  nonLongGain : Nat := 0
  longGain : Nat := 0
  used1231 : Bool := false
  ordinaryRecapture : Nat := 0
  sStock751 : Bool := false
  intellectualPropertyListed : Bool := false
  taxidermyByMakerOrPayer : Bool := false
  tangible : Bool := false
  property6050L : Bool := false
  identifiedRelatedUse : Bool := false
  unrelatedUse : Bool := false
  deducted : Nat := 0
  disposal : Option Date := none
  officerSignsUnderPerjury : Bool := false
  certifiedSubstantialUse : Bool := false
  describesRelatedUse : Bool := false
  statesIntendedUse : Bool := false
  explainsImpossibility : Bool := false
  wholeInterestBasisAndValue : Option (Nat × Nat) := none
  deriving Repr,ToJson,FromJson

def useCertificate (z : PropertyUse) := certification z.officerSignsUnderPerjury
  (z.certifiedSubstantialUse && z.describesRelatedUse) (z.statesIntendedUse && z.explainsImpossibility)
def useTracked (z : PropertyUse) := z.property6050L && z.tangible && z.identifiedRelatedUse
def disposedWithinGiftYear (g : Gift) (z : PropertyUse) :=
  z.disposal.any fun d => d.valid && g.date.valid && g.date.stamp≤d.stamp && d.stamp<10000*g.date.year+1231
def disposedAfterGiftYear (g : Gift) (z : PropertyUse) :=
  z.disposal.any fun d => d.valid && g.date.valid && d.year>g.date.year &&
     (California.Statute.plusDays 1 d).stamp < (ISO.afterMonths g.date 36).stamp
def blockedGain (g : Gift) (z : PropertyUse) :=
  (z.tangible && z.unrelatedUse) || (useTracked z && disposedWithinGiftYear g z && !useCertificate z) ||
    z.intellectualPropertyListed || z.taxidermyByMakerOrPayer
def lostLongGain (g : Gift) (z : PropertyUse) :=
  if blockedGain g z then z.longGain
  else if g.group==.otherPrivateFoundation then
    z.longGain - DRD.ratio (qualifiedPart false g) (fair g.item) z.longGain
  else 0

def reductions170 (x : YearOfCharity) (z : PropertyUse) : List EstimateLine :=
  let g := x.gift
  let a := !isMoney g.item
  let v := fair g.item
  let ok := a && z.nonLongGain+z.longGain ≤ v && z.ordinaryRecapture≤z.nonLongGain
  let gain := if x.basisElection then z.longGain else lostLongGain g z
  let t := ok && z.tangible
  let (price,total) := z.wholeInterestBasisAndValue.getD (0,0)
  let partialOK := total≥v && total>0
  [baseLine ok (reduce v z.nonLongGain gain true) ++ missingEstimate (a && !ok) "Inconsistent sale gains",
   baseLine ok z.nonLongGain,baseLine ok gain,taxLine t "Tangible property",
   baseLine (t && z.unrelatedUse) gain,
   taxUnless (ok && useTracked z && disposedWithinGiftYear g z) (useCertificate z) "Same-year disposal reduces gift",
   baseLine (ok && g.group==.otherPrivateFoundation) gain,
   baseLine (ok && z.intellectualPropertyListed) z.longGain,
   baseLine (ok && z.taxidermyByMakerOrPayer) z.longGain,baseLine ok gain,
   taxLine (ok && z.used1231) "Capital asset except recapture" ++
     taxLine (ok && z.sStock751) "Apply section 751 character to S stock",
   fractionLine (ok && partialOK && z.wholeInterestBasisAndValue.isSome) (v*price) total]

def qualifiedAndSold (q : YearOfCharity) (z : PropertyUse) : List EstimateLine :=
  let g := q.gift
  let k := qualifiedPart false g
  let stock := g.item matches .shares ..
  let (familyStock,allOutstanding) := match g.item with
    | .shares _ _ _ _ _ fam all => (fam,all)
    | _ => (0,0)
  let cost := basis false g.item
  let t := useTracked z
  let a := t && z.deducted>cost
  let window := disposedAfterGiftYear g z
  let c := useCertificate z
  let inc := recapture a window c z.deducted cost
  let test := fun (b : Bool) => taxLine (t && b)
  [baseLine (stock && g.group==.otherPrivateFoundation) k,baseLine stock k,
   taxLine (stock && market g.item) "Quoted on established market",
   taxLine (stock && appreciated false g.date g.item) "Capital gain stock",
   baseLine stock (allOutstanding/10-familyStock),baseLine stock familyStock,
   taxLine false "Former subsection (e)(6)",
   baseLine (a && window) inc ++ numbers (inc>0) ((z.disposal.map (·.year)).getD 0),
   baseLine a z.deducted,baseLine a cost,
   taxUnless (a && window) c "Applicable disposition",
   test (z.disposal.any (fun d => d.year>g.date.year)) "After contribution year",
   test window "Before last day of three years",test c "Donee certification exception",
   taxLine a "Applicable charitable deduction property",test true "Tangible and identified as related",
   test (z.deducted>cost) "Deduction exceeded donated basis",
   test c "Effective officer certification",
   test (z.certifiedSubstantialUse && z.describesRelatedUse) "Related use route",
   test z.certifiedSubstantialUse "Substantial related use certified",test z.describesRelatedUse "Describe actual use and relation",
   test (z.statesIntendedUse && z.explainsImpossibility) "Impossibility route",
   test z.statesIntendedUse "Identify original intended use",test z.explainsImpossibility "Certify and explain infeasibility"]

structure InventoryClaim where
  care : Sections.Care
  property1221 : Bool
  food : Bool
  apparentlyWholesome : Bool
  eligibleSpecialPricing : Bool
  priceOfComparableFood : Nat
  inventories471 : Bool
  capitalization263A : Bool
  electQuarter : Bool
  foodIncomeBase : Nat
  aggregateEnhancedFood : Nat
  equipment : Option Equipment
  sElection : Bool
  holdingCompany : Bool
  deriving Repr,ToJson,FromJson

def inventoryClaimLines (x : YearOfCharity) (z : PropertyUse) (i : InventoryClaim) : List EstimateLine :=
  let corp := x.corporation && !i.sElection
  let gift := Sections.inventoryGift i.care i.property1221 corp i.food i.apparentlyWholesome
  let ok := qualifiesCare gift && !isMoney x.gift.item
  let food := ok && i.food
  let unique := food && i.eligibleSpecialPricing
  let value := if unique then i.priceOfComparableFood else fair x.gift.item
  let basis4 := foodBasis4 (food && i.electQuarter) i.inventories471 i.capitalization263A value (basis false x.gift.item)
  let recaptured := 4*z.ordinaryRecapture
  let first := 4*value-basis4-recaptured
  let upper := 8*value-first-2*recaptured
  let enhanced := min upper (4*basis4)
  let (claimed,carry,corpRoom) := foodLimit i.foodIncomeBase i.aggregateEnhancedFood
  let t := taxLine i.property1221
  let equipmentGift := i.equipment.getD (AnnualTaxLaw.researchEquip 2025)
  let e := i.equipment.isSome
  let qualifiesE := e && corp && !i.holdingCompany && equipmentGift.completed.valid && equipmentGift.gift.valid &&
    equipment false equipmentGift
  let eu := fun (b : Bool) => taxLine (e && b)
  [taxLine ok "Enhanced care gift",taxLine (i.property1221 && gift.relatedUseSolelyIllNeedyInfants) "Required use",
   taxLine (i.property1221 && !i.care.exchangesForValue) "No consideration",
   taxLine (i.property1221 && i.care.writtenBothUses) "Donee assurances",
   taxLine (i.property1221 && Sections.satisfiesFDCA i.care) "Food and drug compliance",
   fractionLine ok enhanced 8,fractionLine ok first 8,fractionLine ok (upper-enhanced) 8,
   taxLine food "Qualifying trade food",taxLine food "Any business donor",
   taxLine (i.food && i.apparentlyWholesome) "Apparently wholesome",
   baseLine food claimed,baseLine (food && !corp) i.foodIncomeBase,baseLine (food && corp) i.foodIncomeBase,
   baseLine food carry ++ numbers (food && carry>0) (x.year+5), baseLine (food && corp) corpRoom,
   taxLine (food && !i.inventories471 && !i.capitalization263A) "Eligible for basis election",
   taxLine (food && !i.inventories471) "Outside section 471",taxLine (food && !i.capitalization263A) "No indirect capitalization",
   fractionLine food basis4 4, taxLine unique "Special food valuation",
   taxLine unique "Disregard internal limits, no market or exclusive production",baseLine unique value,
   t "Apply Emerson food definition",baseLine ok z.ordinaryRecapture,
   fractionLine qualifiesE (enhancedTwice equipmentGift.fmv equipmentGift.basis) 2,
   eu qualifiesE "Research equipment contribution",eu equipmentGift.donee41e6AB "Authorized research institution",
   eu equipmentGift.builtOrAssembled "Built or assembled by donor",
   quarterDate (e && equipmentGift.completed.valid) (ISO.afterMonths equipmentGift.completed 24),
   eu equipmentGift.originalUseByDonee "Original donee use",
   eu (equipmentGift.tangibleInventoryScientific && equipmentGift.usResearchOrTrainingPhysicalBiological) "Qualified US uses",
   eu equipmentGift.noExchange "No exchange",eu equipmentGift.writtenStatements "Use statements",
   eu (2*equipmentGift.unrelatedParts≤equipmentGift.basis) "Outside parts at most half basis",
   eu (corp && !i.holdingCompany && equipmentGift.nonService) "Eligible corporation",
   eu i.sElection "Exclude S corporation",eu i.holdingCompany "Exclude personal holding company",
   eu (!equipmentGift.nonService) "Exclude service organization"]

def inactiveInventory : InventoryClaim :=
  ⟨⟨false,false,false,false,false,false,false,false,0⟩,false,false,false,false,0,false,false,false,0,0,none,false,false⟩

theorem disposal_windows_disjoint (g : Gift) (p : PropertyUse) :
    disposedAfterGiftYear g p → disposedWithinGiftYear g p = false := by
  intro later
  cases e : p.disposal with
  | none => simp [disposedWithinGiftYear,e]
  | some d =>
    simp [disposedAfterGiftYear,e] at later
    have h : ¬d.stamp < 10000*g.date.year+1231 := by
      unfold California.Date.stamp
      omega
    simp [disposedWithinGiftYear,e,h]

end TaxLaw.IncomeDeductionsLaw
