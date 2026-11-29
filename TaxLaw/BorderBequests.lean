import TaxLaw.NonresidentTransfers
namespace TaxLaw.Succession
open Lean SourceReading

-- Compare the same property at the same value. Do not infer a
-- transfer-tax domicile or a treaty from the 1040 residency test.
structure ForeignTransfer where
  domesticStatutesOnlyOrExplicitProRataEstateTreaty : Bool
  thisAsset : Located
  otherEstate : List Located
  expenses : ExpenseNA
  credit : CreditNA
  adjustedEarlierGifts : Nat
  previousSpecificExclusion : Nat
  previousCreditCents : Nat
  approvedCredit2012and13Cents : Nat
  deriving Repr, ToJson, FromJson
structure Compared where
  domesticGross : Nat
  form706NA : Bool
  deductible : Nat
  taxable : Nat
  appliedCreditCents : Nat
  federalEstateCents : Nat
  caPickupCents : Nat
  alternativeGiftCovered : Bool
  alternativeOnlyGiftTaxCents : Nat
  deriving Repr, DecidableEq, ToJson
def compareForeign (y : ForeignTransfer) : Except String Compared := do
  let stock := y.thisAsset
  let group := stock::y.otherEstate
  let gross := (group.map situated).sum
  let world := (group.map Located.estateInterest).sum
  if !y.domesticStatutesOnlyOrExplicitProRataEstateTreaty || world == 0 ||
     y.expenses.stateTaxedPropertyHere > gross || y.expenses.maritalUS > gross then
    throw "Confirm nonresident noncitizen transfer status in 2025, no §2107 or §2108, correct situs, reportable world estate, treaty and prior adjustments. Gift alternative is one direct present interest to a nonspouse, no other tax, deduction or exception."
  let (us,intangible) ← match stock.whereHeld with
      | .physical v | .artwork v .. => pure (v,false)
      | .shares v => pure (v,true)
      | _ => throw "For the gift alternative use shares or physical property."
  let f := mandated ⟨false,gross,y.adjustedEarlierGifts,y.previousSpecificExclusion⟩
  let d := removalNA y.expenses gross world
  let n := gross-d
  let raw := nonresidentTax n y.adjustedEarlierGifts false
  let c := allowanceNA y.credit gross world y.previousCreditCents raw
  let a := raw-c-y.approvedCredit2012and13Cents
  let gift := reaches ⟨true,true,false,intangible,us,us && intangible,false⟩
  let other := if gift then nonresidentTax (Wealth.taxable .nonSpouse stock.estateInterest 0)
                                              y.adjustedEarlierGifts false else 0
  return ⟨gross,f,d,n,c,a,California.Fiduciary.estatePickup a a 0,gift,other⟩
def oneIssuer (location : Location) (reports := true) : ForeignTransfer :=
  ⟨true,⟨2000000,location⟩,[⟨7000000,.physical false⟩,⟨1000000,.insuranceOfDecedent⟩],
     ⟨reports,200000,0,0,0,0⟩,.usual,0,0,0,0⟩
end TaxLaw.Succession
