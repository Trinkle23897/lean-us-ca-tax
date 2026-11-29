import TaxLaw.ReplicatedTax
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
structure Partition where
 legalApplicationAndLienAllocations : Bool
 lateMap : Bool
 localMapExceptionOrSingleParcel : Bool
 parts : Nat
 localNumberException : Bool
 existingHousingDivision : Bool
 mapOrCertifiedWaiver : Bool
 partRealDollars : Nat
 entireRealDollars : Nat
 landLevyOnPartCents : Nat
 wholeLandLevyCents : Nat
 identifiedPersonalOnPartCents : Option Nat
 entirePersonalCents : Nat
 certifiedFixedLienPartCents : Nat
 totalFixedLienCents : Nat
 allPenaltiesCents : Nat
 allCostsCents : Nat
 deriving Repr,ToJson,FromJson
def partitionConditions (q : Partition) :=
 q.legalApplicationAndLienAllocations && (!q.lateMap || q.localMapExceptionOrSingleParcel) &&
 q.parts>0 && (q.parts≤4 || q.localNumberException) &&
 (!q.existingHousingDivision || q.mapOrCertifiedWaiver) && q.entireRealDollars>0 &&
 q.partRealDollars≤q.entireRealDollars && q.landLevyOnPartCents≤q.wholeLandLevyCents &&
 q.certifiedFixedLienPartCents≤q.totalFixedLienCents &&
 q.identifiedPersonalOnPartCents.all (·≤q.entirePersonalCents)
structure Net where
 amountOnPart : Nat
 remainingBill : Nat
 deriving Repr,ToJson,DecidableEq
def ratio (whole penalties cost portionNumerator divisor : Nat) : Net :=
 let gross := whole+penalties+cost
 let d := whole*divisor
 let allocated := min gross ((2*gross*portionNumerator+d)/(2*d))
 ⟨allocated,gross-allocated⟩
theorem complete_partition (w p c n d : Nat) :
 (ratio w p c n d).amountOnPart+(ratio w p c n d).remainingBill=w+p+c := by
 simp only [ratio]; omega
def partition (q : Partition) : Except String Net := do
 let allTax := q.wholeLandLevyCents+q.entirePersonalCents+q.totalFixedLienCents
 if !partitionConditions q || allTax==0 then throw "核对分宗、估值总和、许可与各项债权归属"
 let p := q.identifiedPersonalOnPartCents
 let div := q.entireRealDollars
 let part := (q.landLevyOnPartCents+q.certifiedFixedLienPartCents)*div +
  ((p.map (·*div)).getD (q.partRealDollars*q.entirePersonalCents))
 return ratio allTax q.allPenaltiesCents q.allCostsCents part div
def divided (located : Bool) : Partition :=
 ⟨true,false,false,4,false,false,false,200000,800000,200000,800000,
   if located then some 90000 else none,90000,11000,110000,80000,4000⟩
def separatePurpose : Article "CA:2801" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (currentSecuredLien,recordedInstrument,separatelyValued) := q
    (currentSecuredLien,recordedInstrument || separatelyValued))⟩
def separability : Article "CA:2802" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (undivided,improvementsAlone) := q
    undivided && !improvementsAlone)⟩
def remove : Article "CA:2811" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (lienTax,allTaxes,penalty,costs) := q
    if lienTax≤allTaxes && allTaxes>0 then some (ratio allTaxes penalty costs lienTax 1) else none)⟩
def remainder : Article "CA:2812" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (whole,lienPaid) := q
    whole-lienPaid)⟩
def apply : Article "CA:2821" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (affidavit,executedRecorded,currentFiscal,countyConditions) := q
    (affidavit && executedRecorded && currentFiscal && countyConditions,false))⟩
def valueCheck : Article "CA:2823" :=
  ⟨onFacts (fun q : Partition × Nat × List Nat =>
    let (q,before,afterByParcel) := q
    partitionConditions q && before==afterByParcel.sum && afterByParcel.length==q.parts)⟩
def auditPart : Article "CA:2824" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (assessorSent,auditorEnteredDescriptionsAndValues,computed) := q
    assessorSent && auditorEnteredDescriptionsAndValues && computed)⟩
def assigned : Article "CA:2825" :=
  ⟨direct (fun q : Partition => q.identifiedPersonalOnPartCents.isSome) partition⟩
def spread : Article "CA:2826" :=
  ⟨direct (fun q : Partition => q.identifiedPersonalOnPartCents.isNone) partition⟩
def rest : Article "CA:2827" :=
  ⟨onFacts (fun x : Partition => (partition x).map (·.remainingBill))⟩
end TaxLaw.BillPayment
