import TaxLaw.SaleLien
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
structure Schedule where
 starts : Date
 ends : Date
 closed : List Date
 businessClose : Nat
 approvedCreditDue : Option Date
 deriving Repr,ToJson,FromJson
def deadline (x : Schedule) :=
 (OwnerRedemption.lastWorkingDay x.closed x.starts 32).map (Secured.Moment.mk · x.businessClose)
def deposit (minimum : Nat) := max 500000 ((minimum+9)/10)
def beforeAuction (limit : Moment) (received : Option Moment) :=
 received.any (fun m => m.value<limit.value)
theorem received_at_cutoff (d : Moment) : beforeAuction d (some d)=false := by simp [beforeAuction]
inductive Resolution where
 | pending
 | notSold
 | missedCredit
 | fullPrice (received : Date)
 deriving Repr,ToJson,FromJson
structure Auction where
 calendar : Schedule
 receivedFullOwnerPayoffBeforeOrDuringAttempt : Option Moment
 postmarked : Option Date
 outcome : Resolution
 irs : Option Notice
 powerAndAllNoticesExceptIRSVerified : Bool
 deriving Repr,ToJson,FromJson
structure Interests where
 receiveBefore : Moment
 auctionDateIfHeld : Date
 redeemed : Bool
 saleComplete : Bool
 rightsLostBeforeRevival : Bool
 rightsReviveAfterFailedSale : Bool
 revivalDayCredit : Option Date
 depositForfeitedIfPosted : Bool
 federalIfSold : Option LienEffect
 deriving Repr,ToJson,DecidableEq
def track (a : Auction) : Except String Interests := do
 let s := a.calendar
 if !a.powerAndAllNoticesExceptIRSVerified || !s.starts.valid || s.starts.year != 2025 ||
    !s.ends.valid || s.ends.stamp<s.starts.stamp || s.businessClose≥1440 ||
    !s.closed.all (·.valid) ||
    s.approvedCreditDue.any (fun t => !t.valid || !noticeWindow 0 90 s.ends t) ||
    a.receivedFullOwnerPayoffBeforeOrDuringAttempt.any
      (fun m => !m.day.valid || m.minute≥1440 || m.day.stamp>s.ends.stamp) then
    throw "Review scheduled sale, calendar, receipt, and all state notice requirements."
 let some due := deadline s | throw "Missing last business day."
 let paid := beforeAuction due a.receivedFullOwnerPayoffBeforeOrDuringAttempt
 let r : Interests := ⟨due,s.starts,paid,false,!paid,false,none,false,none⟩
 if paid then
   match a.outcome with
   | .pending | .notSold => return r
   | _ => throw "Redemption before commencement excludes the sale."
 match a.outcome with
 | .pending => return r
 | .notSold => return {r with rightsReviveAfterFailedSale:=true}
 | .missedCredit =>
   let some payment := s.approvedCreditDue | throw "No credit sale."
   let some newDay := Returns.following (California.Statute.plusDays 1 payment) s.closed
     | throw "Missing date for revival."
   return {r with rightsReviveAfterFailedSale:=true, revivalDayCredit:=some newDay,
                  depositForfeitedIfPosted:=true}
 | .fullPrice day =>
   if !day.valid || day.stamp<s.ends.stamp ||
      s.approvedCreditDue.any (fun d => day.stamp>d.stamp) then throw "Review full payment."
   let irs ← a.irs.mapM federalEffect
   return {r with saleComplete:=true,federalIfSold:=irs}
theorem postmark_not_redemption (x : Auction) (mail : Option Date) :
 track {x with postmarked:=mail}=track x := rfl
def reductionSources (whenSale : Date) (partialRed cancellation reductionSpecial : Bool) :=
 partialRed || cancellation || (whenSale.year≥2026 && reductionSpecial)
theorem no_new_discount_2025 (d : Date) (h : d.year=2025) :
 reductionSources d false false true = false := by simp [reductionSources,h]
def postponement (publicAuction declared : Bool) (n : Nat) : Option Bool :=
 if n=0 || n>90 || (publicAuction && !declared) then none
 else some (!publicAuction || n≥8)
def creditSale : Article "CA:3693.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Bool =>
    let (deferred,depositRequired,price,dueDays,consummated) := q
    (deferred && dueDays≤90,if deferred && depositRequired then deposit price else 0,!consummated,0))⟩
def floorBid : Article "CA:3706" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat × Nat × Nat × Bool × Bool × Bool =>
    let (date,timelyRedemption,highest,bid,approved,lesserUnderRatioAsApplicable,redeemedPart,canceledPart,discountedAssessment) := q
    !timelyRedemption && highest && (bid≥approved || (reductionSources date redeemedPart canceledPart discountedAssessment && bid≥lesserUnderRatioAsApplicable)))⟩
def renotify : Article "CA:3706.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (auction,publiclyDeclared,daysLater) := q
    postponement auction publiclyDeclared daysLater)⟩
def lossAndRevival : Article "CA:3707" :=
  ⟨onFacts track⟩
end TaxLaw.DefaultSale
