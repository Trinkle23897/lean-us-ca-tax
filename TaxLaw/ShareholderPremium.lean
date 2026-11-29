import TaxLaw.BoardOpinions
namespace TaxLaw.SpecialTransfers
open SourceReading Procedure Merchants Lean
inductive Offeror where
  | holder | concerted | related267or707bToHolderOrConcerted | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Repurchase where
  considerationFromIssuerOrConcertedToAcquireOwnShares : Bool
  lessThanTwoYearsAtAgreementUnder1223 : Bool
  madeOrThreatenedOfferRequiredOrWouldRequireRegulatoryFiling : Bool
  withinTwoYearPeriodEndingOnAcquisition : Bool
  madeBy : Offeror
  sameTermsOfferedToAllHolders : Bool
  gainOrOtherIncomeIncludingRelatedPayments : Nat
  recognizedDollars : Nat
  deriving Repr,ToJson,FromJson
def reaches (x : Repurchase) :=
  x.considerationFromIssuerOrConcertedToAcquireOwnShares &&
  x.lessThanTwoYearsAtAgreementUnder1223 &&
  x.madeOrThreatenedOfferRequiredOrWouldRequireRegulatoryFiling &&
  x.withinTwoYearPeriodEndingOnAcquisition && x.madeBy != .other
def amount (x : Repurchase) := 50*x.gainOrOtherIncomeIncludingRelatedPayments
def surcharge (x : Repurchase) := if reaches x && !x.sameTermsOfferedToAllHolders then amount x else 0
theorem uniform_offer (x : Repurchase) (u : x.sameTermsOfferedToAllHolders) :
   surcharge x=0 := by simp [surcharge,u]
theorem nonrecognition_independent (x : Repurchase) (n : Nat) :
 surcharge {x with recognizedDollars := n} = surcharge x := rfl
def greenmail : Article "US:5881" :=
 ⟨checked reaches Repurchase.sameTermsOfferedToAllHolders amount (fun _ => 0) surcharge
      (by intro x h; simp [surcharge,h]; split <;> simp_all)⟩
structure RepurchaseReturn where
  income : Personal.Input
  transaction : Repurchase
  firstReceipt : Date
  longTermGain : Bool
  sale303Or302TreatmentAndBothGainsReconciledNoOtherDeductionOrTaxEffects : Bool
  deriving Repr,ToJson,FromJson
structure PremiumTax where
  exciseCentsOnRecipient : Nat
  nominalForm8725Due : Option Date
  federalPersonalNet : Int
  californiaPersonalNet : Int
  totalIncludingSeparateExciseCents : Int
  deriving Repr,ToJson,DecidableEq
/-- Gain recognized under both income taxes is supplied after basis and
    deferral review. The different tax under §5881 is not a Form 1040 line. -/
def repurchased (x : RepurchaseReturn) : Except String PremiumTax := do
 let r := x.transaction
 let b := x.income.base
 let h := b.household
 if !x.sale303Or302TreatmentAndBothGainsReconciledNoOtherDeductionOrTaxEffects ||
   !x.firstReceipt.valid2025 || r.recognizedDollars>r.gainOrOtherIncomeIncludingRelatedPayments ||
   b.california.residence.source?.isSome || x.income.child.isSome ||
   h.longTermGains != 0 || h.shortTermGains != 0 || x.income.rollover?.isSome then
    throw "Verify §1223 term at agreement, offer period through acquisition, recipient, statutory relationships, aggregate and recognized gains."
 let updated := if x.longTermGain then {h with longTermGains:=r.recognizedDollars}
   else {h with shortTermGains:=r.recognizedDollars}
 let tax ← Personal.calculate {x.income with base:={b with household:=updated}}
 let charge := surcharge r
 return ⟨charge,if charge>0 then some (Examination.add 90 x.firstReceipt) else none,
     tax.federal.line.netTax,tax.california.netTax,100*tax.netTax+charge⟩
def purchased (equal : Bool) (yearsShortOfTwo : Bool) : RepurchaseReturn :=
 ⟨Cases.baseline,⟨true,yearsShortOfTwo,true,true,.holder,equal,20000,20000⟩,⟨2025,6,18⟩,true,true⟩
end TaxLaw.SpecialTransfers
