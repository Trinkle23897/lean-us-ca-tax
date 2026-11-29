import TaxLaw.PersonalRegistration
namespace TaxLaw.LicenseFees
open SourceReading Procedure Merchants Lean
inductive Loss where
 | economic (repair market salvage : Nat)
 | nonrepairable
 | theft (policeReport : Date) (unrecoveredAtClaim : Bool)
 deriving Repr,FromJson,ToJson
def establishesLoss (asOf : Date) : Loss → Bool
 | .economic repair market salvage => salvage≤market && repair>market-salvage
 | .nonrepairable => true
 | .theft report missing => missing && report.valid && asOf.stamp≥(California.Statute.plusDays 60 report).stamp
inductive Declaration where
 | signedNotCitedOrConvicted | proofOfDismissal | proofNotGuilty | disqualifyingOrMissing
 deriving DecidableEq, Repr, FromJson, ToJson
structure Lost where
 loss : Loss
 claim : Date
 currentRegisteredSalvageOwner : Bool
 declaration : Declaration
 paidAnnualInLieuLessOffsetDollars : Nat
 eligibleFullMonthsRemaining : Nat
 receivedRefundOrUsedCreditDollars : Nat
 recoveredLater : Bool
 scrappedThenRepairedByOther : Bool
 deriving Repr,FromJson,ToJson
structure Recovery where
 eligibleAtClaim : Bool
 twelfthsOfDollar : Nat
 requestFeeDollars : Nat
 repayDollars : Nat
 newOwnerFullVlf : Bool
 deriving Repr,ToJson,DecidableEq
def lostBill (x : Lost) : Recovery :=
 let eligible := x.claim.valid && x.currentRegisteredSalvageOwner &&
    x.declaration != Declaration.disqualifyingOrMissing &&
    establishesLoss x.claim x.loss && x.eligibleFullMonthsRemaining ≤ 12
 let theft := match x.loss with | .theft .. => true | _ => false
 ⟨eligible,if eligible then x.paidAnnualInLieuLessOffsetDollars*x.eligibleFullMonthsRemaining else 0,
  15,if theft && x.recoveredLater then x.receivedRefundOrUsedCreditDollars else 0,
  x.scrappedThenRepairedByOther && x.receivedRefundOrUsedCreditDollars>0⟩
theorem claim_not_early (x : Lost) (d : Date) (missing : Bool)
 (h : x.loss = .theft d missing) (early : x.claim.stamp < (California.Statute.plusDays 60 d).stamp) :
 (lostBill x).eligibleAtClaim = false ∧ (lostBill x).twelfthsOfDollar=0 := by
 simp [lostBill,h,establishesLoss,Nat.not_le_of_gt early]
theorem recovery_claws_back (x : Lost) (d : Date) (t : Bool) (h : x.loss = .theft d t)
 (recovered : x.recoveredLater) : (lostBill x).repayDollars=x.receivedRefundOrUsedCreditDollars := by
 simp [lostBill,h,recovered]
def dayFromReport (days : Nat) (recovered : Bool) : Lost :=
 let report : Date := ⟨2025,5,1⟩
 ⟨.theft report true,California.Statute.plusDays days report,true,.signedNotCitedOrConvicted,
  216,4,if recovered then 72 else 0,recovered,false⟩
def noRenewalPenalty (original firstUseOrDue application : Date) (originalRegistration
 paymentEnclosed timelyNonOperation titleTransfer : Bool) :=
 let start := if originalRegistration then original else firstUseOrDue
 start.valid && application.valid &&
 (if originalRegistration then paymentEnclosed else timelyNonOperation) &&
 application.stamp ≤ (California.Statute.plusDays (if titleTransfer || originalRegistration then 20 else 0) start).stamp
def discretionaryWaiver (unawareOfPriorDueOnTransfer faultlessNoIntent allFeesPaid
 currentYearDevice matchingCard agencyGrantsBoth : Bool) :=
 let both := unawareOfPriorDueOnTransfer && currentYearDevice && matchingCard
 ((unawareOfPriorDueOnTransfer || faultlessNoIntent) && allFeesPaid,both,both && agencyGrantsBoth)
def leaseCollection (addressesProvided paidOnDemand : Bool) (daysAfterDemand : Nat) (bonaFideTransfer : Bool) :=
 let timely := paidOnDemand && daysAfterDemand ≤ 30
 let defaulted := !timely && daysAfterDemand>30
 (addressesProvided && !defaulted,defaulted,bonaFideTransfer && timely)
def due_10851 : Article "CA:10851" :=
  ⟨onFacts (fun q : Date × Option Date =>
    let (expiry,differentDueDay) := q
    differentDueDay.getD expiry)⟩
def receipt_10852 : Article "CA:10852" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (payment,identifiesVehicle) := q
    payment && !identifiesVehicle)⟩
def delinquent_10853 : Article "CA:10853" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (coach,highway,paid) := q
    !coach && highway && !paid)⟩
def codePenalty_10854 : Article "CA:10854" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (coach,late,vehicleCode9554Amount) := q
    if !coach && late then vehicleCode9554Amount else 0)⟩
def dishonor_10854_1 : Article "CA:10854.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (unpaidFirst,charge,redeposits) := q
    (if unpaidFirst then charge else 0,unpaidFirst && redeposits<1))⟩
def timing_10856 : Article "CA:10856" :=
  ⟨onFacts (fun q : Bool × Date × Date × Date × Bool × Bool × Bool × Bool =>
    let (coach,due,firstUse,applied,original,paid,certified,titleTransfer) := q
    !coach && noRenewalPenalty due firstUse applied original paid certified titleTransfer)⟩
def repossessed_10857 : Article "CA:10857" :=
  ⟨onFacts (fun q : Date × Date × Date × Bool =>
    let (due,possession,paid,legalOwner) := q
    legalOwner && due.stamp<possession.stamp && possession.stamp≤paid.stamp && paid.stamp≤(California.Statute.plusDays 60 possession).stamp)⟩
def waivers_10858 : Article "CA:10858" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (unaware,noFault,allPaid,device,card,granted) := q
    discretionaryWaiver unaware noFault allPaid device card granted)⟩
def lien_10876 : Article "CA:10876" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (dueUnpaid,vehicleConcerned,anyVehicleSameOwner,fee,penalty) := q
    if dueUnpaid && (vehicleConcerned || anyVehicleSameOwner) then fee+penalty else 0)⟩
def remedy_10877 : Article "CA:10877" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (amountDue,notTransferredToFTB) := q
    amountDue && notTransferredToFTB)⟩
def transferFTB_10878 : Article "CA:10878" :=
  ⟨onFacts (fun q : Bool × Date × Nat × Nat × Nat × Nat =>
    let (listedDelinquency,issue,debt,maximumUnder706_050,bankAccount,minimumUnder704_220) := q
    (listedDelinquency,if listedDelinquency && issue.stamp≥20220101 then some (min debt maximumUnder706_050,min debt (bankAccount-minimumUnder704_220)) else none))⟩
def lease_10879 : Article "CA:10879" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
    let (addresses,paid,days,transferred) := q
    leaseCollection addresses paid days transferred)⟩
def error_10901 : Article "CA:10901" :=
  ⟨onFacts (fun q : Nat × Date × Option Date × Bool =>
    let (erroneousAmount,paid,timelyClaim,discovered) := q
    let owes := timelyClaim.any (fun (d : Date) => d.valid && paid.stamp≤d.stamp && d.stamp≤(months paid 36).stamp)
    (if owes then erroneousAmount else 0,if discovered && !owes then erroneousAmount else 0))⟩
def loss_10902 : Article "CA:10902" :=
  ⟨onFacts lostBill⟩
def agency_10951 : Article "CA:10951" :=
  ⟨onFacts (fun delegated10878 : Bool => if delegated10878 then "FTB" else "DMV")⟩
def staff_10952 : Article "CA:10952" :=
  ⟨direct (fun necessary : Bool => necessary) (fun _ => "Director may employ and set salaries.")⟩
end TaxLaw.LicenseFees
