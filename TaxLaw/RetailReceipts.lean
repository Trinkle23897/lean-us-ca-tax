import TaxLaw.QuarterExcise
namespace TaxLaw.RetailExcise
open SourceReading Procedure Merchants Lean
inductive Transfer where
 | adult
 | medicinal (patientOrCaregiver card governmentID : Bool)
 | donation26071
 | unsoldSample26153
 | soldSampleByLicensee
 deriving Repr,DecidableEq,ToJson,FromJson
def noSale : Transfer → Bool
 | .donation26071 | .unsoldSample26153 => true
 | _ => false
def medical : Transfer → Bool
 | .medicinal patient card id => Products.medicalRelief (.medicinalCannabis true patient card id)
 | _ => false
def excise (t : Transfer) (receipts r : Nat) :=
 if noSale t then 0 else California.ppm receipts r
def salesBase (t : Transfer) (other6012 exciseDue : Nat) :=
 if noSale t || medical t then 0 else other6012+exciseDue
theorem relief_is_separate (g r : Nat) :
 excise (.medicinal true true true) g r = excise .adult g r ∧
 salesBase (.medicinal true true true) g (excise .adult g r) = 0 :=
 ⟨rfl,rfl⟩
theorem sample_sold (g r : Nat) :
 excise .soldSampleByLicensee g r = excise .adult g r ∧
 excise .unsoldSample26153 g r = 0 := ⟨rfl,rfl⟩
structure Purchase where
 day : Date
 transfer : Transfer
 gross34011Cents : Nat
 other6012Cents : Nat
 situs : California.Sales.Location
 licensedRetailer : Bool
 approved : Option Approval
 excisePaidAtSale : Bool
 receiptSeparatelyStated : Bool
 paidToState : Bool
 excessiveCollectedCents : Nat
 returnedExcessCents : Nat
 predicatesAndBasesVerified : Bool
 deriving Repr,ToJson,FromJson
structure Slip where
 excisePPM : Nat
 exciseCents : Nat
 salesBaseCents : Nat
 salesCents : Nat
 debtBeforeOffsetCents : Nat
 retainedCents : Nat
 toRemitBeforePaymentsCents : Nat
 buyerDischarged : Bool
 collectionOrReceiptFailure : Bool
 reviewUseTax : Bool
 nominalQuarterDeadline : Date
 deriving Repr,DecidableEq,ToJson
def compute (x : Purchase) : Except String Slip := do
 if !x.predicatesAndBasesVerified || x.returnedExcessCents>x.excessiveCollectedCents ||
     (noSale x.transfer && (x.gross34011Cents+x.other6012Cents≠0)) then
    throw "Verify classification, gross receipts, separate sales base, consideration and refunds."
 if !x.licensedRetailer && x.transfer != .soldSampleByLicensee then
    throw "Unlicensed activity requires a separate liability determination."
 if let some n := x.approved then
    if !n.cdtfaNotice.valid || n.agencyNotifiedOfLoss.any
        (fun u => !u.valid || u.stamp<n.cdtfaNotice.stamp) then
       throw "Invalid compensation notice."
 let r ← TobaccoLaw.needReview (rate x.day)
 let s ← TobaccoLaw.needReview (California.Sales.locationRate x.day x.situs)
 let t := excise x.transfer x.gross34011Cents r
 let base := salesBase x.transfer x.other6012Cents t
 let retained := retainCents x.day x.licensedRetailer x.approved t
 let subtotal := debt t x.excessiveCollectedCents x.returnedExcessCents
 return ⟨r,t,base,California.ppm base s,subtotal,retained,subtotal-retained,
    t==0 || relieved x.paidToState x.receiptSeparatelyStated,
    !noSale x.transfer && (!x.receiptSeparatelyStated || (t>0 && !x.excisePaidAtSale)),
    noSale x.transfer,HistoricalLevies.monthFollowingEnd x.day⟩
def sale (month day : Nat) (t : Transfer) : Purchase :=
 let c := if noSale t then 0 else 10000
 ⟨⟨2025,month,day⟩,t,c,c,.verifiedAllIn 72500,true,some ⟨true,⟨2024,12,12⟩,none⟩,
  true,true,false,0,0,true⟩
def levy_34011_2 : Article "CA:34011.2" :=
  ⟨onFacts compute⟩
def cumulative_34021 : Article "CA:34021" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (otherwise,exciseDue) := q
    otherwise+exciseDue)⟩
def reports_34015 : Article "CA:34015" :=
  ⟨onFacts (fun q : Date × Option Date × Bool =>
    let (day,override,monthlyRequired) := q
    (override.getD (HistoricalLevies.monthFollowingEnd day),if monthlyRequired then some (following day 25) else none))⟩
end TaxLaw.RetailExcise
