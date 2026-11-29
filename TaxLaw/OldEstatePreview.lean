import TaxLaw.EstateAdministration
namespace TaxLaw.Legacy
open Lean Succession
open California (Date)

inductive Pickup where
  | death (base : CreditComparison)
  | skipped (base : HistoricalGST)
  deriving Repr, ToJson, FromJson
structure Assessment where
  kind : Pickup
  mustFileFederally : Bool
  datePrescribedFederal : Date
  grantedThrough : Option Date
  monthsLate : Nat
  federalEstateWaiver : Bool
  provedReasonable : Bool
  interestDueCentsIndependently : Nat
  moneyReceivedCents : Nat
  booksAndGoverningProceduresConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure BillOld where
  returnDue : Option Date
  federalExtensionCopy : Bool
  overdueAfter : Option Date
  liableCents : Nat
  lateCents : Nat
  interestCents : Nat
  postedCents : Posted
  outstandingCents : Nat
  deriving DecidableEq, Repr, ToJson
def pickupReview (x : Assessment) : Except String BillOld := do
  let (gst,d,c,n) ← match x.kind with
    | .death v =>
        if legacyGrossValid v && (v.date.year < 2005 ||
           (v.allowableBeforeAllocationCents == 0 && v.federalWithCA == v.federalIfNoCA)) &&
           (v.wholeFederalGross > 0 || v.allowableBeforeAllocationCents == 0) then
            pure (false,v.date,decide (v.finalFederalGrossHere > 0),legacyCents v)
        else throw "Confirm eligible historical ending, federal full comparison, positive estate and attribution. No estate credit for deaths after 2004."
    | .skipped h =>
        if h.event.year ≥ 2005 && h.federalCreditCents > 0 then throw "No state GST credit for post-2004 transfers."
        else match gstCents h with
          | some m => pure (true,h.event,connectedGST h,m)
          | none => throw "Provide valid historical transfer and property fractions."
  let a : Return := ⟨d,c,x.mustFileFederally,x.datePrescribedFederal,x.grantedThrough,n⟩
  let filing := if gst then oldGST a else oldEstate a
  if !x.booksAndGoverningProceduresConfirmed || !x.datePrescribedFederal.valid ||
       d.stamp > x.datePrescribedFederal.stamp || d.year > 2025 ||
       !x.grantedThrough.all (fun e => e.valid && e.stamp ≥ x.datePrescribedFederal.stamp) ||
       (!filing && (n > 0 || x.monthsLate != 0)) || (n == 0 && x.interestDueCentsIndependently > 0) then
    throw "Limited to a verified legacy taxable distribution/termination or a domestic estate with CA situs, including interest amounts and due dates. No installments, other penalties, or ambiguous historical filing duties."
  let p := if gst then 0 else delinquency n x.monthsLate x.provedReasonable x.federalEstateWaiver
  let i := x.interestDueCentsIndependently
  let paid := payFirst gst x.moneyReceivedCents n p i
  let late := if n == 0 then none else some (if gst then returnDue a else dueEstate d)
  return ⟨if filing then some (returnDue a) else none,filing && !gst && a.actualExtension.isSome,
          late,n,p,i,paid,(n+p+i)-x.moneyReceivedCents⟩
def pickupExample (year := 2004) (waived := false) : Assessment :=
  let old := year ≤ 2004
  let value : CreditComparison := ⟨⟨year,12,31⟩,2000000,6000000,
         if old then 9000000 else 0,120000000,if old then 117000000 else 120000000⟩
  ⟨.death value,true,⟨year+1,9,30⟩,some ⟨year+2,3,31⟩,if old then 2 else 0,waived,false,
       if old then 180000 else 0,if old then 700000 else 0,true⟩
def generationExample (year := 2004) : Assessment :=
  let old := year ≤ 2004
  let p : HistoricalGST := ⟨⟨year,12,31⟩,true,true,true,if old then 8000000 else 0,1500000,6000000⟩
  ⟨.skipped p,true,⟨year+1,4,15⟩,none,if old then 2 else 0,false,false,
       if old then 180000 else 0,if old then 700000 else 0,true⟩
end TaxLaw.Legacy
