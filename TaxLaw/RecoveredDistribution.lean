import TaxLaw.DirectoryDuties
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
inductive Ground where
 | shipped (day : Date) (outOfStateUseOrSale previouslyDeliveredHere : Bool)
 | returned (price approvedRestock cashOrCredit : Nat)
 deriving Repr,ToJson,FromJson
structure Claim where
 filed : Date
 basis : Ground
 coveredPaidCents : Nat
 alreadyRecovered : Nat
 electCredit : Bool
 actionCompletedWithin90 : Bool
 otherwiseValidIncludingClaimPeriod : Bool
 deriving Repr,ToJson,FromJson
def applies (x : Claim) :=
 x.otherwiseValidIncludingClaimPeriod && x.filed.valid &&
 match x.basis with
 | .shipped day destined received => day.valid && destined && !received &&
     day.stamp≤x.filed.stamp && x.filed.stamp≤(monthEndAfter day 3).stamp
 | .returned p costs paid => costs≤p && p-costs≤paid
def isExport : Ground → Bool
 | .shipped .. => true | _ => false
structure Allowance where
 refundCents : Nat
 creditCents : Nat
 noExportInterest : Bool
 returnedGoodsNowUntaxed : Bool
 deriving Repr,ToJson,DecidableEq
def divided (x : Claim) : Allowance :=
 let a := if applies x then x.coveredPaidCents-x.alreadyRecovered else 0
 ⟨if x.electCredit then 0 else a,if x.electCredit then a else 0,
  a>0 && isExport x.basis && x.actionCompletedWithin90,
  !isExport x.basis && untaxed false true (a>0 || x.alreadyRecovered>0)⟩
def returnedGoods (n : Nat) : Claim :=
 ⟨⟨2025,11,28⟩,.returned 12000 200 n,3000,0,true,true,true⟩
def exportedGoods (soldHere : Bool) : Claim :=
 {returnedGoods 11800 with basis:=.shipped ⟨2025,9,20⟩ true soldHere,electCredit:=false}
theorem no_double_relief (x : Claim) :
 ((divided x).refundCents=0 ∨ (divided x).creditCents=0) ∧
 (divided x).refundCents+(divided x).creditCents≤x.coveredPaidCents-x.alreadyRecovered := by
 unfold divided; grind
theorem local_delivery (x : Claim) (d : Date) (intended : Bool) :
 applies {x with basis:=.shipped d intended true}=false := by simp [applies]
def stampLimitation (due paid : Date) (finalDay : Option Date) :=
 later (later (months due 36) (some (months paid 6))) (finalDay.map (fun d => months d 6))
def unused_30176 : Article "CA:30176" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (unusedFace,originalDiscount) := q
    unusedFace-originalDiscount)⟩
def shipped_30176_1 : Article "CA:30176.1" :=
  ⟨direct (fun x : Claim => isExport x.basis) divided⟩
def restocked_30176_2 : Article "CA:30176.2" :=
  ⟨direct (fun x : Claim => !(isExport x.basis)) divided⟩
def damaged_30177 : Article "CA:30177" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat × Nat =>
    let (affixed,preUnfitUnsalableOrDestroyed,postUnfitOrUnsalable,creditedReturnOrReplacement,adequateRequiredProof,face,discount) := q
    if affixed && adequateRequiredProof && (preUnfitUnsalableOrDestroyed || (postUnfitOrUnsalable && creditedReturnOrReplacement)) then face-discount else 0)⟩
def listingCredit_30177_5 : Article "CA:30177.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (qualifiesJ1,netCoveredStamps,taxArts2And3) := q
    if qualifiesJ1 then netCoveredStamps+taxArts2And3 else 0)⟩
def overpaid_30178 : Article "CA:30178" :=
  ⟨onFacts (fun q : Date × Date × Option Date =>
    let (due,paid,determinationFinal) := q
    stampLimitation due paid determinationFinal)⟩
def exportPeriod_30178_1 : Article "CA:30178.1" :=
  ⟨onFacts (fun exported : Date => monthEndAfter exported 3)⟩
def divided_30178_2 : Article "CA:30178.2" :=
  ⟨onFacts divided⟩
def divided_30179_1 : Article "CA:30179.1" :=
  ⟨onFacts divided⟩
def bounds_30179 : Article "CA:30179" :=
  ⟨onFacts (fun q : Date × Option Date × Date × Nat =>
    let (periodEnd,creditInterestThrough,earlierNoticeOrApproval,imposedInterestOnCoveredAmount) := q
    (following periodEnd 26, creditInterestThrough.getD (following earlierNoticeOrApproval 25), imposedInterestOnCoveredAmount))⟩
def exception_30180 : Article "CA:30180" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (stampPurchase,articleStart,sectionNum) := q
    stampPurchase && ([30201,30221,30241].contains articleStart || [30185,30362,30366].contains sectionNum))⟩
end TaxLaw.Stamped
