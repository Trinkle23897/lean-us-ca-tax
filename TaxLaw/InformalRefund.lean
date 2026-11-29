import TaxLaw.LateCredit
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
structure Claim where
  written : Bool
  signedByEachOrAgent : Bool
  specificGrounds : Bool
  isClass : Bool
  authorizedWritingForEveryMember : Bool
  deriving Repr,ToJson,FromJson
def written (q : Claim) :=
  q.written && q.signedByEachOrAgent && q.specificGrounds && (!q.isClass || q.authorizedWritingForEveryMember)
def content : Article "CA:19322" := ⟨onFacts written⟩
def closedClaim : Article "CA:19321" :=
  ⟨onFacts (fun q : Nat × Bool × Nat =>
    let (claimed,actionFinal,allowed) := q
    if actionFinal then min claimed allowed else claimed)⟩
structure TaxPayment where
  legallyPaid : Date
  dollars : Nat
  deriving Repr,ToJson,FromJson
def keepPayment (endDate : Date) (q : TaxPayment) :=
  (Remedy.back endDate 84).stamp≤q.legallyPaid.stamp && q.legallyPaid.stamp≤endDate.stamp
def recentPayments (endDate : Date) (ps : List TaxPayment) :=
  ((ps.filter (keepPayment endDate)).map (·.dollars)).sum
theorem too_old (d : Date) (p : TaxPayment) (ps : List TaxPayment)
   (old : p.legallyPaid.stamp < (Remedy.back d 84).stamp) :
    recentPayments d (p::ps)=recentPayments d ps := by
  simp [recentPayments,keepPayment,Nat.not_le.mpr old]
structure PriorClaim where
  grounds : Claim
  claimedBeforeFullPayment : Date
  ordinaryLastDayForThisPortion : Date
  fullPayment : Option Date
  allPayments : List TaxPayment
  requestedOverpayment : Nat
  bankruptcy120 : Bool
  noNoticeAsOf : Date
  validDatesAmountsPartialWhenClaimedNoOtherExceptions : Bool
  deriving Repr,ToJson,FromJson
structure Informal where
  tolls19306Here : Bool
  effectiveForOtherPurposes : Option Date
  limitUnderSevenYears : Option Nat
  nominalSilenceEnds : Option Date
  mayTreatSilenceAsDenial : Bool
  deriving Repr,DecidableEq,ToJson
def silenceEnds (full : Date) (bankruptcy : Bool) := if bankruptcy then days 120 full else months full 6
def informal (x : PriorClaim) : Informal :=
  let t := written x.grounds && x.claimedBeforeFullPayment.stamp≤x.ordinaryLastDayForThisPortion.stamp
  let f := if t then x.fullPayment else none
  let endDate := f.map (silenceEnds · x.bankruptcy120)
  ⟨t,f,f.map (fun d => min (recentPayments d x.allPayments) x.requestedOverpayment),
     endDate,endDate.any (fun d => d.stamp < x.noNoticeAsOf.stamp)⟩
def tollOnly : Article "CA:19322.1" :=
  ⟨direct PriorClaim.validDatesAmountsPartialWhenClaimedNoOtherExceptions informal⟩
theorem full_payment_first (x : PriorClaim) (unpaid : x.fullPayment=none) :
   (informal x).limitUnderSevenYears=none ∧ (informal x).mayTreatSilenceAsDenial=false := by
  simp [informal,unpaid]
def silentFTB : Article "CA:19331" :=
  ⟨onFacts (fun x : Date × Bool × Date × Bool =>
     let (effectiveFiling,title11,today,noticeMailed) := x
     !noticeMailed && (silenceEnds effectiveFiling title11).stamp < today.stamp)⟩
def informalDate (x : PriorClaim) : Except String Informal := do
  if !x.validDatesAmountsPartialWhenClaimedNoOtherExceptions ||
     ![x.claimedBeforeFullPayment,x.ordinaryLastDayForThisPortion,x.noNoticeAsOf].all (·.valid) ||
      x.claimedBeforeFullPayment.year < 2026 || x.claimedBeforeFullPayment.stamp>x.noNoticeAsOf.stamp ||
     x.fullPayment.any (fun d => !d.valid || d.stamp ≤ x.claimedBeforeFullPayment.stamp ||
       d.stamp > x.noNoticeAsOf.stamp || !x.allPayments.any (fun p => p.legallyPaid==d)) ||
     !x.allPayments.all (fun p => p.legallyPaid.valid && p.dollars>0 &&
           p.legallyPaid.stamp≤(x.fullPayment.getD x.noNoticeAsOf).stamp) then
    throw "Only a partial initial claim for the same 2025 assessment, with actual final payment date and no notice."
  return informal x
def unfinished (paid late : Bool) : PriorClaim :=
  let d : Date := ⟨2033,5,if late then 5 else 4⟩
  let a : TaxPayment := ⟨⟨2026,5,4⟩,12500⟩
  ⟨⟨true,true,true,false,false⟩,⟨2027,12,15⟩,⟨2030,4,15⟩,
    if paid then some d else none, if paid then [a,⟨d,3000⟩] else [a],7000,false,⟨2033,11,16⟩,true⟩
end TaxLaw.ReleaseRefund
