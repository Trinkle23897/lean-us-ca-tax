import TaxLaw.DistrictPortions
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
inductive Tender where
 | currency | coins | check | draft | moneyOrder | wire | card
 | warrant | certificate | other
 deriving Repr,DecidableEq,ToJson,FromJson
def paper (t : Tender) := [Tender.check,.draft,.moneyOrder].contains t
def eftRequired (ordered : Bool) (latestSecuredPair latestUnsecuredCents : Nat) :=
 ordered && max latestSecuredPair latestUnsecuredCents ≥ 5000000
def certificateValid (countyOrEligibleCharter covered timely arrearsPaid : Bool) (day expires : Date) :=
 countyOrEligibleCharter && covered && (timely || arrearsPaid) &&
   day.valid && expires.valid && day.stamp ≤ expires.stamp
inductive Clearance where | pending | complete | returned
 deriving DecidableEq,Repr,ToJson,FromJson
structure Reversal where
 effectiveOn : Option Date
 needsConfirmation : Bool
 cancelEntryLienRemains : Bool
 additionalCents : Nat
 deriving Repr,DecidableEq,ToJson
def reversed (s : Clearance) (honoredOrAccepted : Date) (authorized actual : Nat) : Reversal :=
 match s with
 | .pending => ⟨none,true,false,0⟩
 | .returned => ⟨none,false,true,min authorized actual⟩
 | .complete => ⟨some honoredOrAccepted,false,false,0⟩
theorem returned_not_paid (d : Date) (n a : Nat) :
 (reversed .returned d n a).effectiveOn=none ∧
 (reversed .returned d n a).additionalCents≤a := ⟨rfl,Nat.min_le_right _ _⟩
def warrantGood (yearIssuerMatch registrationOrder : Bool) (votes members amount taxes : Nat) :=
 yearIssuerMatch && registrationOrder && members>0 && votes≤members && 5*votes≥4*members && amount≤taxes
def postage (marked earlierProof : Option Date) :=
 CountyEqualization.earlier marked earlierProof
def soleMedia : Article "CA:2501" :=
  ⟨onFacts (fun q : Tender × Bool =>
    let (t,chapterAuthorized) := q
    t != Tender.other && chapterAuthorized)⟩
def coins : Article "CA:2502" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (legalOrReceivable,refusedPropertyCoins) := q
    legalOrReceivable && !refusedPropertyCoins)⟩
def specialFunds : Article "CA:2503" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (specialLevy,paysAsDirected) := q
    !specialLevy || paysAsDirected)⟩
def eft : Article "CA:2503.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (paperOrigin,terminalPhoneComputerOrTape,accountOrder) := q
    !paperOrigin && terminalPhoneComputerOrTape && accountOrder)⟩
def requireEFT : Article "CA:2503.2" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Clearance × Date × Nat × Nat =>
    let (ordered,pair,single,clearance,acceptance,authorized,processingAndNotice) := q
    (eftRequired ordered pair single,reversed clearance acceptance authorized processingAndNotice))⟩
def negotiable : Article "CA:2504" :=
  ⟨onFacts paper⟩
def certificate : Article "CA:2505" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date × Date =>
    let (county,covered,timely,chargesPaid,tendered,expires) := q
    certificateValid county covered timely chargesPaid tendered expires)⟩
def paperCredit : Article "CA:2506" :=
  ⟨onFacts (fun q : Clearance × Date =>
    let (s,accepted) := q
    (reversed s accepted 0 0).effectiveOn)⟩
def bankDeposit : Article "CA:2507" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (dailyDirect,dailyBank,total,cashierChecksIntoTreasury) := q
    dailyDirect || (dailyBank && total==cashierChecksIntoTreasury))⟩
def refundBank : Article "CA:2508" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (returned,inCashiersCheck,cents) := q
    if returned && inCashiersCheck then cents else 0)⟩
def unpaid : Article "CA:2509" :=
  ⟨onFacts (fun s : Clearance => s==.returned)⟩
def returnedFee : Article "CA:2509.1" :=
  ⟨onFacts (fun q : Clearance × Date × Nat × Nat =>
    let (s,accepted,dulyAuthorized,actual) := q
    (reversed s accepted dulyAuthorized actual).additionalCents)⟩
def recordCancellation : Article "CA:2510" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (canceled,sameRecord,immediateNotice) := q
    !canceled || (sameRecord && immediateNotice))⟩
def warrantOrder : Article "CA:2511" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Nat =>
    let (matchesYearAndCounty,registrationOrder,votes,allMembers,amount,bill) := q
    warrantGood matchesYearAndCounty registrationOrder votes allMembers amount bill)⟩
def chargeback : Article "CA:2511.1" :=
  ⟨onFacts (fun q : Clearance × Date × Nat × Nat =>
    let (s,dateHonored,cost,charge) := q
    reversed s dateHonored charge cost)⟩
def mailedClaim : Article "CA:2513" :=
  ⟨onFacts (fun q : Bool × Bool × Option Date × Option Date =>
    let (listedApplicationStatementOrClaim,usMail,mark,provenEarlier) := q
    if listedApplicationStatementOrClaim && usMail then postage mark provenEarlier else none)⟩
def repayment : Article "CA:2514" :=
  ⟨onFacts (fun q : Bool × Nat × Date =>
    let (controllerAndLenderImpoundDuplicate,amount,replicated) := q
    if controllerAndLenderImpoundDuplicate then some (amount,California.Statute.plusDays 60 replicated) else none)⟩
def laterTitle : Article "CA:2515" :=
  ⟨onFacts (fun q : Bool × Date × Bool =>
    let (ownershipChangeAfterNotice,processed,lienRecorded) := q
    (if ownershipChangeAfterNotice then some (California.Statute.plusDays 60 processed) else none,lienRecorded))⟩
def notePenalty : Article "CA:2516" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (transfereeFails480,added,penalty) := q
    if transfereeFails480 then some (added,penalty) else none)⟩
end TaxLaw.BillPayment
