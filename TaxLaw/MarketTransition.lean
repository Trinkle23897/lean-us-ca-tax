import TaxLaw.RetailReceipts
namespace TaxLaw.RetailExcise
open SourceReading Procedure Merchants Lean
structure Market where
 retail : Date
 supplied : Date
 relatedOrOtherNonArmsLength : Bool
 wholesaleCents : Nat
 approvedMarkupPPM : Nat
 receiptsCents : Nat
 transfer : Transfer
def average (x : Market) :=
 if x.relatedOrOtherNonArmsLength then x.receiptsCents
 else x.wholesaleCents+California.ppm x.wholesaleCents x.approvedMarkupPPM
def marketTax (x : Market) :=
 let date := California.Statute.plusDays 90 x.supplied
 (excise x.transfer (average x) 150000,
    if x.relatedOrOtherNonArmsLength && date.stamp>x.retail.stamp then x.retail else date)
def oldRetail (cutoff : Bool) (x : Market) :=
 x.retail.valid && x.supplied.valid && x.supplied.stamp≤x.retail.stamp &&
 x.retail.stamp≥20180101 && (!cutoff || x.retail.stamp<20230101)
theorem different_periods (x : Market) (r : Nat) (h : rate x.retail=some r) :
 oldRetail true x = false := by
 unfold oldRetail rate at *
 grind
structure Prior where
 commercialEntry : Date
 firstQualifyingTransfer : Option Date
 personalOrMedical11362 : Bool
 designatedGiftOrExemptSample : Bool
 quantityThousandthsOfTaxUnit : Nat
 adjustedUnitCents : Nat
def taxablePrior (suspension : Bool) (x : Prior) :=
 x.commercialEntry.valid && x.commercialEntry.stamp≥20180101 &&
 !(x.personalOrMedical11362 || x.designatedGiftOrExemptSample) &&
 (!suspension || (x.commercialEntry.stamp<20220701 &&
  !(x.firstQualifyingTransfer.any (fun d => d.stamp≥20220701))))
def weightCents (x : Prior) := (x.quantityThousandthsOfTaxUnit*x.adjustedUnitCents+500)/1000
theorem suspension (x : Prior) (h : x.commercialEntry.stamp≥20220701) :
 taxablePrior true x = false := by simp [taxablePrior,show ¬x.commercialEntry.stamp<20220701 by omega]
def giftStart (implementation : Option Date) : Date :=
 match implementation with
 | some d => if d.stamp<20200301 then d else ⟨2020,3,1⟩
 | none => ⟨2020,3,1⟩
def market_34010 : Article "CA:34010" :=
  ⟨onFacts average⟩
def oldMarket_34011 : Article "CA:34011" :=
  ⟨direct (oldRetail false) marketTax⟩
def transitionMarket_34011 : Article "CA:34011" :=
  ⟨direct (oldRetail true) marketTax⟩
def prepaid_34011_01 : Article "CA:34011.01" :=
  ⟨onFacts (fun q : Date × Date × Bool × Nat × Nat =>
    let (paid,retail,retailerNowLiable,distributorTaxPaid,olderOutstanding) := q
    (if paid.stamp<20230101 && retail.stamp≥20230101 && retailerNowLiable then distributorTaxPaid else 0,olderOutstanding,20230401,false))⟩
def oldDuty_34012 : Article "CA:34012" :=
  ⟨direct (taxablePrior false) weightCents⟩
def suspendedDuty_34012 : Article "CA:34012" :=
  ⟨direct (taxablePrior true) weightCents⟩
def gift_34012_1 : Article "CA:34012.1" :=
  ⟨onFacts (fun q : Date × Option Date × Bool × Bool × Bool × Bool =>
    let (d,implementation,medicinalDesignated,certWrittenLicensed,diverted,goodFaith) := q
    let start := giftStart implementation
    let designated := start.stamp≤d.stamp && d.stamp<(months start 60).stamp && medicinalDesignated
    (designated,designated && certWrittenLicensed && diverted,designated && certWrittenLicensed && goodFaith))⟩
def sample_34012_2 : Article "CA:34012.2" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat =>
    let (d,sample26153,subsequentlySoldByLicensee,dutyAsCultivatorToday) := q
    let exempt := d.stamp≥20220101 && sample26153
    (exempt,if exempt && subsequentlySoldByLicensee then dutyAsCultivatorToday else 0))⟩
def previousDebts_34012_5 : Article "CA:34012.5" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Date × Date =>
    let (required,excess,refunded,olderPaidExcess,paid,returnDay) := q
    (debt required excess refunded, if paid.stamp≤returnDay.stamp && returnDay.stamp≤(months paid 36).stamp then min refunded olderPaidExcess else 0))⟩
end TaxLaw.RetailExcise
