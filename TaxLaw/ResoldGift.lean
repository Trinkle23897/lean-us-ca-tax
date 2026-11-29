import TaxLaw.PatentDisclosure
namespace TaxLaw.Sections
open Lean
open California Charity
structure Resold where
  originalGift : Date
  disposed : Date
  item : Items
  valueWithSimilar : Nat
  amountAllowedUS : Nat
  amountAllowedCA : Nat
  federalBasis : Nat
  californiaBasis : Nat
  organizationStatedUseRelated : Bool
  statement : Signed
  noReasonToKnowUntil : Option Date
  /-- Earlier-year tangible gift to same original donee, later
    disposition, deduction claimed, ordinary corporate
    donor qualifying for each separate rule, calendar years. -/
  priorDeductionsAndFactsReviewed : Bool
  deriving Repr,ToJson,FromJson
structure Filing8282 where
  requiredCopyAndFiling : Bool
  fields : List ListedField
  nominalDeadline : Option Date
  federalCertificate : Bool
  stateCertificate : Bool
  federalIncomeAdded : Nat
  stateCorporateIncomeAdded : Nat
  deriving Repr,ToJson

def disposedNow (x : Resold) : Except String Filing8282 := do
  let d := x.originalGift
  let endExclusive := ISO.afterMonths d 36
  if !x.priorDeductionsAndFactsReviewed || !x.disposed.valid2025 ||
     !d.valid || d.year < 2010 || d.year ≥ 2025 ||
     (d.month == 2 && d.day == 29) || x.disposed.stamp == endExclusive.stamp ||
     x.item.monetary || x.item.entireItem > x.valueWithSimilar ||
     x.amountAllowedUS > x.valueWithSimilar || x.amountAllowedCA > x.californiaBasis ||
     x.noReasonToKnowUntil.any (fun y => !y.valid || y.stamp < x.disposed.stamp) then
    throw "Verify tangible gift, aggregate similar items, prior-year deductions and disposition. Anniversary or leap-day facts need review."
  let federal := preserves false x.statement
  let localCert := preserves true x.statement
  let related := x.organizationStatedUseRelated
  let r : DoneeRecords :=
    ⟨true,false,x.valueWithSimilar,x.disposed.stamp < endExclusive.stamp,related && federal,false⟩
  let used : Disposed := ⟨civilDay d,civilDay x.disposed,civilDay ⟨d.year,12,31⟩,
    civilDay endExclusive-1,r,true,related,false,x.amountAllowedUS,x.federalBasis⟩
  let state := {used with donorBasis := x.californiaBasis,claimedDeductionAllowed := x.amountAllowedCA}
  let obliged := return8282 x.item r
  let attach := applicableProperty used && related && federal
  return ⟨obliged,if obliged then disclosure false attach else [],
    send8282 x.item r x.disposed x.noReasonToKnowUntil,federal,localCert,
    restoredIncome false used x.statement,restoredIncome true state x.statement⟩
def museum2025 (substantial : Bool) : Resold :=
  ⟨⟨2023,3,10⟩,⟨2025,6,11⟩,⟨false,false,8000,false⟩,8000,8000,3000,3000,3000,true,
    ⟨true,true,substantial,true,false,false⟩,none,true⟩
end TaxLaw.Sections
