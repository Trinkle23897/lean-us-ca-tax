import TaxLaw.TrustReceipts
namespace TaxLaw.SaleProceeds
open SourceReading Procedure Merchants Lean
inductive Delivery where
 | postal (compliant : Bool) (postmark : Option Date) (received : Date)
 | privateCarrier (compliantIRSOrCountyDesignation : Bool) (outsideDatedSlip : Option Date)
 | independentlyConfirmed (day : Date)
 deriving Repr,ToJson,FromJson
def filed : Delivery → Option Date
 | .postal ok mark day =>
   if ok && day.valid && (mark.getD day).stamp≤day.stamp then some (mark.getD day) else none
 | .privateCarrier verified stamp => if verified then stamp else none
 | .independentlyConfirmed t => some t
theorem no_postmark (d : Date) (h : d.valid) :
 filed (.postal true none d) = some d := by simp [filed,h]
structure Claim where
 deedRecorded : Date
 sent : Delivery
 recordedBeforeDeedAndInterestAtSale : Bool
 adequateBoardProof : Bool
 assigned : Bool
 datedExplicitPostSaleWriting : Bool
 mutualFullValueFactsDisclosed : Bool
 forOtherPerson : Bool
 proofOfSourceAmountAndDirectFreeAlternative : Bool
 boardDecisionDay : Option Date
 deriving Repr,ToJson,FromJson
def properClaimant (c : Claim) :=
 c.recordedBeforeDeedAndInterestAtSale && c.adequateBoardProof &&
 (!c.assigned || (c.datedExplicitPostSaleWriting && c.mutualFullValueFactsDisclosed)) &&
 (!(c.assigned || c.forOtherPerson) || c.proofOfSourceAmountAndDirectFreeAlternative)
theorem no_hidden_assignment (c : Claim) (h : c.assigned=true) (n : c.mutualFullValueFactsDisclosed=false) :
 properClaimant c=false := by simp [properClaimant,h,n]
structure Status where
 actualDate : Date
 nominalCutoff : Date
 timely : Bool
 meetsOrdinaryFilingTest : Bool
 nominalDecisionReviewThrough : Option Date
 deriving Repr,ToJson,DecidableEq
def claimDate (c : Claim) : Except String Status := do
 let some post := filed c.sent | throw "No verified filing date."
 if !post.valid || post.year<2025 || post.year>2026 || !c.deedRecorded.valid ||
    post.stamp<c.deedRecorded.stamp ||
    c.boardDecisionDay.any (fun d => !d.valid || d.stamp<post.stamp) then
    throw "Review enacted version, pre-deed filing or inconsistent dates."
 let limit := months c.deedRecorded 12
 let onTime := post.stamp≤limit.stamp
 return ⟨post,limit,onTime,onTime && properClaimant c,
   c.boardDecisionDay.map (California.Statute.plusDays 90)⟩
inductive Proceedings where
 | clear | rescissionPending | refusedNoSuit (refusal : Date) | courtPending
 | finalPermitsOrdinaryDistribution (order : Date) | rescinded
 deriving Repr,ToJson,FromJson
def payoutDate (recorded : Date) (process : Proceedings) : Option Date :=
 let ordinary := months recorded 12
 match process with
 | .clear => some ordinary
 | .refusedNoSuit d => some (OwnerRedemption.laterDate ordinary (months d 12))
 | .finalPermitsOrdinaryDistribution d => some (OwnerRedemption.laterDate ordinary d)
 | _ => none
def needNotice (gross : Nat) : Bool := gross>15000
def excessNotice (sale : Date) (gross publication : Nat) (found : Bool) :=
 if !needNotice gross then none else
 let mode := if found then "county mail" else if publication<gross then "publish weekly for three weeks"
             else "publication excused after reasonable inquiry"
 some (California.Statute.plusDays 90 sale,mode)
def tiers (money : Nat) : List Nat → List Nat × Nat
 | [] => ([],money)
 | c::rest =>
    let more := tiers (money-c) rest
    (min money c::more.1,more.2)
theorem tiers_conserve (money : Nat) (priority : List Nat) :
 (tiers money priority).1.sum + (tiers money priority).2 = money := by
 induction priority generalizing money with
 | nil => simp [tiers]
 | cons c rest ih =>
    have := ih (money-c)
    simp [tiers]
    omega
theorem no_owner_until_liens (money : Nat) (priority : List Nat) :
 (tiers money priority).2 = money-priority.sum := by
 induction priority generalizing money with
 | nil => simp [tiers]
 | cons c rest ih => simp [tiers,ih]; omega
structure Proceeds where
 account : Trust
 sale : Date
 recorded : Date
 distributeOn : Date
 dispute : Proceedings
 allowed4676Expense : Nat
 lienClaimsInPriorityOrderEqualWithinGroups : List (List Nat)
 ownerClaimWeights : List Nat
 boardOrderAndAllClaimsTimelyCompleteVerified : Bool
 deriving Repr,ToJson,FromJson
structure Allocation where
 beforeClaims : Funds
 requiredNoticeBy : Option Date
 firstOrdinaryDistribution : Option Date
 held : Nat
 lienPayouts : List (List Nat)
 ownerPayouts : List Nat
 unclaimedPendingDisposition : Nat
 deriving Repr,ToJson,DecidableEq
def validProcess (start endDate : Date) : Proceedings → Bool
 | .refusedNoSuit d | .finalPermitsOrdinaryDistribution d =>
   d.valid && d.stamp≥start.stamp && d.stamp≤endDate.stamp
 | _ => true
def proceeds (x : Proceeds) : Except String Allocation := do
 if !x.boardOrderAndAllClaimsTimelyCompleteVerified || !x.sale.valid || x.sale.year != 2025 ||
   !x.recorded.valid || !x.distributeOn.valid || x.sale.stamp>x.recorded.stamp ||
   x.distributeOn.stamp<x.recorded.stamp || !validProcess x.recorded x.distributeOn x.dispute then
    throw "Review all claims, order, fiscal year, rights and status."
 let funds ← divide x.account
 let gross := funds.excessBefore4676
 let due := if needNotice gross then some (California.Statute.plusDays 90 x.sale) else none
 if x.allowed4676Expense>gross || (due.isNone && x.allowed4676Expense>0) then
   throw "Review actual §4676 notice expenses."
 let amt := gross-x.allowed4676Expense
 let date := payoutDate x.recorded x.dispute
 let result : Allocation := ⟨funds,due,date,amt,[],[],0⟩
 if !date.any (fun d => d.stamp≤x.distributeOn.stamp) then return result
 let groups := x.lienClaimsInPriorityOrderEqualWithinGroups
 let (tiersPaid,remaining) := tiers amt (groups.map List.sum)
 let creditors ← (tiersPaid.zip groups).mapM (fun (c,g) => distribute c g)
 if x.ownerClaimWeights.isEmpty then
    return {result with held:=0,lienPayouts:=creditors,unclaimedPendingDisposition:=remaining}
 let owners ← distribute remaining x.ownerClaimWeights
 return {result with held:=0,lienPayouts:=creditors,ownerPayouts:=owners}
def released : Article "CA:4674" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (timeExpired,unclaimed,unrecoveredAllowed) := q
    if timeExpired then some (unclaimed-unrecoveredAllowed) else none)⟩
def delegateFunds : Article "CA:4675.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (countyOfficer,boardResolution,enumerated,procedures,recordingRequired) := q
    countyOfficer && boardResolution && enumerated && procedures && recordingRequired)⟩
def claimsTimeline : Article "CA:4675" :=
  ⟨onFacts (fun q : Claim × Proceeds =>
    let (claim,amount) := q
    (claimDate claim,proceeds amount))⟩
def postNotice : Article "CA:4676" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Bool =>
    let (sale,excessFund,publication,found) := q
    excessNotice sale excessFund publication found)⟩
end TaxLaw.SaleProceeds
