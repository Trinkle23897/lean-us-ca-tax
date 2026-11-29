import TaxLaw.CarrierRefund
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

-- Preserve the distinction between a claim sent to either official under
-- §12978 and the filing with the board from which §13104 runs.
structure RefundAction where
  demand : Demand
  claimBoardFiled : Date
  actionOn : Date
  noticeMailed : Option Date
  groundsInClaim : Bool
  competentCountyCourtWithAGOffice : Bool
  actualPayingInsurer : Bool
  byOrInNameOfAssignee : Bool
  overpaymentClaimedCents : Nat
  disallowedCents : Nat
  seekingCents : Nat
  reliefServiceAndAllOtherTermsEstablished : Bool
  deriving Repr, ToJson, FromJson
def noActionYet (p : RefundAction) :=
  !(p.noticeMailed.any (·.stamp ≤ p.actionOn.stamp))
def mayDeemDenied (p : RefundAction) :=
  (Procedure.months p.claimBoardFiled 6).stamp < p.actionOn.stamp && noActionYet p
def afterDenial (p : RefundAction) :=
  p.noticeMailed.any (fun d => Procedure.withinDays (Home.ordinal d) 90 (Home.ordinal p.actionOn))
def actionGrounds (p : RefundAction) :=
  preserved p.demand && p.groundsInClaim && p.seekingCents > 0 && p.competentCountyCourtWithAGOffice
def suitOnClaim (p : RefundAction) :=
  actionGrounds p && ((mayDeemDenied p && p.seekingCents ≤ p.overpaymentClaimedCents) ||
    (afterDenial p && p.seekingCents ≤ p.disallowedCents))

def antiInjunction : Article "CA:13101" :=
  ⟨direct (fun stateOrOfficerAndInterference : Bool => stateOrOfficerAndInterference)
    (fun _ => "bar legal and equitable process to prevent assessment or collection under this part")⟩
def claimRequired : Article "CA:13102" := ⟨adopt Procedure.noClaimNoAction⟩
def afterLetter : Article "CA:13103" :=
  ⟨direct afterDenial (fun p => (suitOnClaim p,"board defendant, Attorney General defends"))⟩
def unaddressed : Article "CA:13104" := ⟨direct mayDeemDenied suitOnClaim⟩
def actionExpired : Article "CA:13105" := ⟨adopt Procedure.lostDemands⟩
def judgementInterest : Article "CA:13107" :=
  ⟨direct (fun p : Procedure.JudgmentInterest × Bool => !p.2 && Procedure.judgmentStops p.1)
    (fun p => (p.1.illegallyCollected,p.1.paymentDay,p.1.selectedDay,"§6591.5 annual rate subject to §12984"))⟩
def barAssignment : Article "CA:13108" := ⟨adopt Procedure.noAssigneeJudgment⟩

structure Court where
  administrative : Proceeds
  mayDeemNow : Bool
  inWindowAfterMail : Bool
  meetsModeledFilingConditions : Bool
  judgmentBarDueToIdentity : Bool
  deriving Repr, ToJson, DecidableEq
def denied (x : RefundAction) : Except String Court := do
  let a := x.demand
  let dates := [x.actionOn,x.claimBoardFiled,a.overpaid] ++ x.noticeMailed.toList ++
    a.assessmentFinal.toList ++ a.approved.toList ++ a.writtenSpecificClaimFiledWithEither.toList
  if !x.reliefServiceAndAllOtherTermsEstablished || !dates.all Date.valid || a.taxYear != 2025 ||
     a.overpaid.stamp > x.claimBoardFiled.stamp || x.disallowedCents > x.overpaymentClaimedCents ||
     x.noticeMailed.any (·.stamp < x.claimBoardFiled.stamp) ||
     a.writtenSpecificClaimFiledWithEither.any (fun d => d.stamp < a.overpaid.stamp ||
       d.stamp > x.claimBoardFiled.stamp) || a.approved.any (·.stamp < a.overpaid.stamp) then
    throw "Supply timely, grounded claims and verify agency action, venue, service, holidays, overpayment and assessment dates."
  return ⟨proceeds a, mayDeemDenied x,afterDenial x,suitOnClaim x,
     !x.actualPayingInsurer || x.byOrInNameOfAssignee⟩

theorem denial_paths (p : RefundAction) (d : Date) (m : p.noticeMailed = some d)
    (alreadyMailed : d.stamp ≤ p.actionOn.stamp) : mayDeemDenied p = false := by
  simp [mayDeemDenied,noActionYet,m,alreadyMailed]

def challengeExample (late := false) (noticeDays : Option Nat := none) : RefundAction :=
  let filing : Date := if late then ⟨2031,4,2⟩ else ⟨2031,4,1⟩
  let issued : Date := ⟨2031,7,9⟩
  let a : Demand := ⟨2025,false,some ⟨2030,10,1⟩,⟨2030,8,29⟩,some filing,
    noticeDays.map (fun _ => issued),noticeDays.isSome,8000000,2750000,1200000⟩
  ⟨a,filing,noticeDays.map (fun n => California.Statute.plusDays n issued) |>.getD ⟨2031,10,3⟩,
   noticeDays.map (fun _ => issued),true,true,true,false,5500000,250000,250000,true⟩

def transmitCollected : Article "CA:13151" :=
  ⟨direct (fun d : Debt => totalDebt d > 0)
    (fun d => (totalDebt d,"Treasurer for Insurance Tax Fund; commissioner records receipts by insurer for Controller"))⟩
def drawFund : Article "CA:13152" :=
  ⟨direct (fun controllerOrder : Bool => controllerOrder)
    (fun _ => "refunds under this part or transfer to General Fund")⟩
def compensationDeposit : Article "CA:13153" :=
  ⟨direct (fun p : Carrier × Nat => p.1 == .compensationFund)
     (fun p => (p.2,annualDay 2025 false,"must pay §12203 amount into Insurance Tax Fund"))⟩
def withinPower : Article "CA:13170" :=
  ⟨direct (fun p : Office × Bool => p.2)
    (fun p => (p.1,"may prescribe, adopt, enforce and prescribe extent without retroactivity within own authority"))⟩

end TaxLaw.Insurers
