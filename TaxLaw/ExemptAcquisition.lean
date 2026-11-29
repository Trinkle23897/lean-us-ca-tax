import TaxLaw.VoidAssessment
namespace TaxLaw.RollRepair
open SourceReading Procedure Merchants Lean
def earlier (base : Date) (other : Option Date) :=
 if let some d := other then if d.stamp < base.stamp then d else base else base
def allocationDay (recorded : Date) (actual authorized : Option Date) :=
 earlier (earlier recorded actual) authorized
theorem recorded_upper_bound (r : Date) (a b : Option Date) :
 (allocationDay r a b).stamp≤r.stamp := by
 unfold allocationDay earlier
 grind
def smallTax (localRule : Bool) (amount : Nat) := localRule && amount<2000
def route (power localTwenty unpaidAtDefault earlyTransfer : Bool) (amount : Nat) :=
 if power then "no unsecured transfer"
 else if !(unpaidAtDefault || earlyTransfer) then "escrow or award"
 else if smallTax localTwenty amount then "canceled"
 else "unsecured"
theorem no_transfer_at_power (a b c : Bool) (amount : Nat) :
 route true a b c amount="no unsecured transfer" := by simp [route]
structure Take where
 fiscalYear : Nat
 exemptionAndDataVerified : Bool
 purchaseOrEminent : Bool
 recorded : Date
 possession : Option Date
 earliestRightToPossession : Option Date
 currentTaxWithCharges : Option Nat
 priorYearAmountIfUnknown : Option Nat
 oldUnpaid : Nat
 localEarlyTransfer : Bool
 localSmallCancellation : Bool
 powerNow : Bool
 unpaidAtDefault : Bool
 deriving Repr,ToJson,FromJson
structure Split where
 apportionmentDate : Date
 daysWithOwner : Nat
 priorNotCanceledHere : Nat
 fromCurrent : Nat
 canceledCurrent : Option Nat
 lienMovesToProceeds : Bool
 ifCurrentStillUnpaid : String
 deriving Repr,ToJson,DecidableEq
def acquired (t : Take) : Except String Split := do
 let d := allocationDay t.recorded t.possession t.earliestRightToPossession
 let start := California.Date.mk t.fiscalYear 7 1
 let next := months start 12
 if !t.exemptionAndDataVerified || !t.recorded.valid ||
   !(t.possession.toList++t.earliestRightToPossession.toList).all (·.valid) ||
   d.year != 2025 || d.stamp≤t.fiscalYear*10000+101 || d.stamp≥next.stamp ||
   t.currentTaxWithCharges.isSome==t.priorYearAmountIfUnknown.isSome then
     throw "Verify acquisition method, exempt status, fiscal year, and a single current or prior amount."
 let n := civilDay d-civilDay start
 let some whole := t.currentTaxWithCharges.orElse (fun _ => t.priorYearAmountIfUnknown)
   | throw "Missing current or fallback amount."
 let some part := OwnerRedemption.allocated whole n (civilDay next-civilDay start)
   | throw "Verify apportionment convention for this partial year."
 return ⟨d,n,t.oldUnpaid,part,t.currentTaxWithCharges.map (· - part),t.purchaseOrEminent,
         if part=0 then "none" else route t.powerNow t.localSmallCancellation t.unpaidAtDefault t.localEarlyTransfer part⟩
def acquisition : Article "CA:5081" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (usExemptUnderFederal,publicEntityExemptUnderState) := q
    usExemptUnderFederal || publicEntityExemptUnderState)⟩
def earliestTime : Article "CA:5082" :=
  ⟨onFacts (fun q : Date × Option Date × Option Date =>
    let (record,actual,right) := q
    allocationDay record actual right)⟩
def instrument : Article "CA:5082.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (copiesBoth,indicatedDay,cancellationRequest,mapAttached) := q
    copiesBoth && indicatedDay && cancellationRequest && mapAttached)⟩
def toPrice : Article "CA:5083" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (exemptNegotiatedOrEminent,adValoremLien) := q
    exemptNegotiatedOrEminent && adValoremLien)⟩
def priorLien : Article "CA:5084" :=
  ⟨onFacts (fun unpaidPriorAtAcquisition : Nat => unpaidPriorAtAcquisition)⟩
def noFiscalTax : Article "CA:5085" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (exemptListedMethod,betweenLienAndFiscal,yearTax) := q
    if exemptListedMethod && betweenLienAndFiscal then yearTax else 0)⟩
def allocateYear : Article "CA:5086" :=
  ⟨onFacts acquired⟩
def whenCancel : Article "CA:5086.1" :=
  ⟨onFacts (fun noticeDay50821 : Date => noticeDay50821)⟩
def refund : Article "CA:5086.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (canceledCreatesRefund,processed,notifiedPayer) := q
    !canceledCreatesRefund || (processed || notifiedPayer))⟩
def collectFromTransferor : Article "CA:5087" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (boardRule,power,accrued) := q
    if boardRule && !power then some accrued else none)⟩
def forbid : Article "CA:5088" :=
  ⟨onFacts (fun power3691 : Bool => power3691)⟩
def minor : Article "CA:5089" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (authorized,amountFY) := q
    smallTax authorized amountFY)⟩
def transferBalance : Article "CA:5090" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat =>
    let (transfer,collectible,purchaseOrAward,paidByEntity) := q
    (transfer,min collectible purchaseOrAward,paidByEntity))⟩
def proposal : Article "CA:5091" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (exemptPurpose,allAuthorities,extentAndCompletionAndTimely) := q
    (!exemptPurpose || (allAuthorities && extentAndCompletionAndTimely),false))⟩
def delinquentRelief (scheme : Plan) (feet : Nat) : LocalEvent :=
 ⟨⟨2025,4,10⟩,⟨2025,10,1⟩,.chiquita true true true,some ⟨2025,9,2⟩,true,false,52000,scheme,true,true,feet⟩
def reportPast (audit transfer : Bool) : Increased :=
 ⟨.ordinary (if audit then some ⟨2025,3,1⟩ else none),⟨2020,5,5⟩,⟨2025,8,20⟩,
     7500000,1000000,12000,true,transfer,true⟩
def misposted (extra : Nat) : Wrong :=
 ⟨.redemption false true true,⟨2024,12,10⟩,⟨2025,6,13⟩,true,true,true,400000,450000,extra,
     ⟨2025,5,29⟩,⟨2025,5,29⟩,true⟩
def statePurchase (estimated : Bool) : Take :=
 ⟨2025,true,true,⟨2025,10,15⟩,some ⟨2025,10,2⟩,some ⟨2025,10,1⟩,
    if estimated then none else some 365000,if estimated then some 328500 else none,
    50000,true,false,false,false⟩
end TaxLaw.RollRepair
