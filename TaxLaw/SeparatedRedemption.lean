import TaxLaw.RedemptionError
namespace TaxLaw.OwnerRedemption
open SourceReading Procedure Merchants Lean
-- Amounts are cents. Fractional shares need a separately justified
-- county convention. Never impute a missing denominator as zero.
def allocated (amount numerator denominator : Nat) :=
 if denominator=0 || numerator>denominator || amount*numerator%denominator != 0
 then none else some (amount*numerator/denominator)
def paidShare (installmentsHere partExFee wholeExFee : Nat) :=
 allocated installmentsHere partExFee wholeExFee
structure SeparateYear where
 applicableParcelRateTax : Nat
 certifiedSpecialLien : Nat
 supplementalValueShown4154 : Bool
 wholePersonalAndPossessoryTax : Nat
 parcelValue : Nat
 valueWithoutPossessoryImprovementsAndPersonalty : Nat
 wholeTaxesAndLiens : Nat
 delinquentPenalties : Nat
 costs : Nat
 monthsCharged : Nat
 deriving Repr,ToJson,FromJson
def baseAmount (y : SeparateYear) : Option Nat := do
 let share ← if y.supplementalValueShown4154 then some 0 else
   allocated y.wholePersonalAndPossessoryTax y.parcelValue
      y.valueWithoutPossessoryImprovementsAndPersonalty
 return y.applicableParcelRateTax+y.certifiedSpecialLien+share
def portions (y : SeparateYear) (thisTax : Nat) : Option (Nat × Nat) := do
 let penalty ← allocated y.delinquentPenalties thisTax y.wholeTaxesAndLiens
 let cost ← allocated y.costs thisTax y.wholeTaxesAndLiens
 let other := y.wholeTaxesAndLiens-thisTax
 let a := thisTax*y.monthsCharged*15
 let b := other*y.monthsCharged*15
 if a%1000 != 0 || b%1000 != 0 then none else
   some (thisTax+penalty+cost+a/1000,other+(y.delinquentPenalties-penalty)+(y.costs-cost)+b/1000)
def yearly (y : SeparateYear) := (baseAmount y).bind (portions y)
structure Parcels where
 years : List SeparateYear
 perParcelFee : Nat
 backPaidOnWhole : Nat
 rightDatesValuationsAndOrdinarySection4103RatesVerified : Bool
 deriving Repr,ToJson,FromJson
structure Allocation where
 partCredit : Nat
 remainingCredit : Nat
 toRedeemPart : Nat
 toRedeemRemainder : Nat
 deriving Repr,ToJson,DecidableEq
def allocateBack (pr rem feeCents back credit : Nat) : Allocation :=
 ⟨credit,back-credit,pr+feeCents-credit,rem+feeCents-(back-credit)⟩
theorem split_bill (pr rem feeCents back credit : Nat)
 (h : credit ≤ back) (i : credit ≤ pr) (j : back-credit≤rem) :
 let a := allocateBack pr rem feeCents back credit
 a.toRedeemPart+a.toRedeemRemainder+back = pr+rem+2*feeCents := by
 simp [allocateBack]; omega
def separate (x : Parcels) : Except String Allocation := do
 if !x.rightDatesValuationsAndOrdinarySection4103RatesVerified || x.years.isEmpty then
   throw "Verify the two separate parcels, all years, and 1.5 percent monthly accrual."
 let some totals := x.years.mapM yearly | throw "Review shares or fractional amounts."
 let a := (totals.map Prod.fst).sum
 let b := (totals.map Prod.snd).sum
 let some cr := paidShare x.backPaidOnWhole a (a+b) | throw "Review credit apportionment."
 if cr>x.backPaidOnWhole || cr>a || x.backPaidOnWhole-cr>b then throw "Review excess credit."
 return allocateBack a b x.perParcelFee x.backPaidOnWhole cr
def lienNeeded (years : List (SeparateYear × Nat)) (allRemoved : Bool) (charge : Nat) :=
 (years.mapM (fun (y,n) => portions y n)).map (fun pieces : List (Nat × Nat) =>
     (pieces.map Prod.fst).sum+(if allRemoved then charge else 0))
def partialBalance (amount setup charges taxes : Nat) :=
 (setup-amount, charges-(amount-setup), taxes-(amount-setup-charges))
theorem charges_first (amount setup charges taxes : Nat) (h : amount≤setup+charges) :
 (partialBalance amount setup charges taxes).2.2=taxes := by
 unfold partialBalance
 dsimp
 omega
def access : Article "CA:4131" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (defaulted,power,terminated) := q
    defaulted && (!power || !terminated))⟩
def distinct : Article "CA:4132" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (undivided,improvements,personalPossessoryOrNonValueLevy) := q
    (undivided && !improvements,personalPossessoryOrNonValueLevy))⟩
def lienPrice : Article "CA:4141" :=
  ⟨onFacts (fun q : List (SeparateYear × Nat) × Bool × Nat =>
    let (y,allRemoved,charge) := q
    lienNeeded y allRemoved charge)⟩
def removeCredit : Article "CA:4142" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (whole,portion,wholeExFee) := q
    paidShare whole portion wholeExFee)⟩
def paymentList : Article "CA:4143" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat × Nat × Nat =>
    let (boardApproved,accepted,delinquency,hasOrdinance,feeWithinActualCostAndCeiling,received,penaltiesInterestCosts,taxes) := q
    if boardApproved && accepted && delinquency then some (partialBalance received (if hasOrdinance then feeWithinActualCostAndCeiling else 0) penaltiesInterestCosts taxes,false,false,true) else none)⟩
def individualParcel : Article "CA:4151" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (affidavit,collectorCurrentSeparate,recordedInstrument,authorizedOrdinance,actualCost) := q
    if recordedInstrument && (affidavit || collectorCurrentSeparate) then some (if authorizedOrdinance then actualCost else 0) else none)⟩
def spread : Article "CA:4153" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool × Bool =>
    let (before,here,there,requested,adequateSecurity) := q
    (here+there==before,requested && adequateSecurity))⟩
def shown : Article "CA:4154" :=
  ⟨direct SeparateYear.supplementalValueShown4154 baseAmount⟩
def notShown : Article "CA:4155" :=
  ⟨direct (fun y : SeparateYear => !y.supplementalValueShown4154) baseAmount⟩
def onePiece : Article "CA:4156" :=
  ⟨onFacts (fun x : Parcels => (separate x).map Allocation.toRedeemPart)⟩
def remainderPiece : Article "CA:4157" :=
  ⟨onFacts (fun x : Parcels => (separate x).map Allocation.toRedeemRemainder)⟩
def creditsForPart : Article "CA:4158" :=
  ⟨onFacts (fun x : Parcels => (separate x).map Allocation.partCredit)⟩
def remainderRules : Article "CA:4159" :=
  ⟨onFacts (fun otherwiseSpecial : Bool => !otherwiseSpecial)⟩
end TaxLaw.OwnerRedemption
