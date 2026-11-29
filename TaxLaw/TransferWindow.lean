import TaxLaw.CharitableDraws

namespace TaxLaw.Retirement
open Lean SourceReading
open California (Date)

inductive Origin where | traditional | employee | annuity403b
  deriving Repr, ToJson, FromJson, DecidableEq

structure Transfer where
  origin : Origin
  toIRA : Bool
  direct : Bool
  received : Date
  redeposited : Date
  previousIndirectIRAReceipt : Option Date := none
  waivedSixty : Bool := false
  qualifiedLoanOffsetReturnDeadline : Option Date := none
  gross : Nat
  deposited : Nat
  requiredPart : Nat := 0
  hardship : Bool := false
  substantiallyEqualAtLeastAnnual : Bool := false
  lifeOrJoint : Bool := false
  term : Nat := 0
  deriving Repr, ToJson, FromJson

def twelveSeparate (x : Transfer) :=
  x.direct || x.origin != .traditional || !x.toIRA ||
    x.previousIndirectIRAReceipt.all (fun d => (ISO.afterMonths d 12).stamp ≤ x.received.stamp)
def qualifiedTransfer (x : Transfer) :=
  if x.origin != .traditional && (x.hardship ||
       (x.substantiallyEqualAtLeastAnnual && (x.lifeOrJoint || x.term ≥ 10)))
    then 0 else x.gross-x.requiredPart
def lastDay (x : Transfer) :=
  x.qualifiedLoanOffsetReturnDeadline.getD (California.Statute.plusDays 60 x.received)
def allowedTransfer (x : Transfer) :=
  twelveSeparate x && (x.direct || (x.waivedSixty && x.qualifiedLoanOffsetReturnDeadline.isNone) ||
     x.redeposited.stamp ≤ (lastDay x).stamp)
def deferred (x : Transfer) :=
  if allowedTransfer x then min (qualifiedTransfer x) x.deposited else 0

-- Federal 20% mandatory withholding on a cash eligible employer
-- distribution paid to the participant. Excludes IRA withholding,
-- annual payments under $200, offsets and any choice of extra amounts.
def mandatoryCents (x : Transfer) :=
  let t := qualifiedTransfer x
  if x.origin == .traditional || t < 200 || x.qualifiedLoanOffsetReturnDeadline.isSome then 0
  else (if x.direct then t-deferred x else t)*20

def employerRollover : Article "US:402" :=
  ⟨direct (fun x => x.origin == .employee) deferred⟩
def annuityRollover : Article "US:403" :=
  ⟨direct (fun x => x.origin == .annuity403b) deferred⟩

theorem required_not_rolled (x : Transfer) (h : x.requiredPart ≤ x.gross) :
    deferred x + x.requiredPart ≤ x.gross := by
  unfold deferred qualifiedTransfer; split <;> grind
theorem direct_no_year_lock (x : Transfer) (h : x.direct) :
    deferred x = min (qualifiedTransfer x) x.deposited := by
  simp [deferred,allowedTransfer,twelveSeparate,h]
theorem waiver_not_enough (x : Transfer) (h : twelveSeparate x = false) :
    deferred x = 0 := by simp [deferred,allowedTransfer,h]

structure Remittance where
  personal : Personal.Input
  birth : Date
  transfer : Transfer
  relief : Early.Relief
  fullyPretaxLiveEligibleTraditionalDestinationsNoOtherFlows : Bool
  factsIncludingWaiversAndLoanOffsetVerifiedAnyIneligibleDepositResolved : Bool
  deriving Repr, ToJson, FromJson
structure FinalTransfer where
  eligibleDistribution : Nat
  indirectDeadline : Date
  oneYearSatisfied : Bool
  deferredAmount : Nat
  distributionIncluded : Nat
  rejectedDeposit : Nat
  mandatoryWithholdingCents : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def transfer (q : Remittance) : Except String FinalTransfer := do
  let x := q.transfer
  let plan := x.origin != .traditional
  let p := q.personal
  let h := p.base.household
  if !q.fullyPretaxLiveEligibleTraditionalDestinationsNoOtherFlows ||
      !q.factsIncludingWaiversAndLoanOffsetVerifiedAnyIneligibleDepositResolved ||
      !resident p || h.pensions != 0 || !validDates p q.birth x.received ||
      !x.redeposited.valid || x.redeposited.stamp < x.received.stamp ||
      x.deposited > x.gross || x.requiredPart > x.gross ||
      (x.requiredPart > 0 && h.head.age < 73) ||
      (x.direct && (x.requiredPart != 0 || x.deposited != x.gross || qualifiedTransfer x != x.gross)) ||
      !x.previousIndirectIRAReceipt.all (fun t => t.valid && (ISO.afterMonths t 12).valid &&
         t.stamp ≤ x.received.stamp) ||
      !x.qualifiedLoanOffsetReturnDeadline.all (fun d => plan && !x.direct && d.valid && d.year == 2026) then
    throw "Verify plan eligibility, pretax cash, dates and destination. A direct transfer must be entirely eligible. Resolve ineligible deposits, late elections, withholding/payment credits or excess separately."
  let keep := deferred x
  let taxable := x.gross-keep
  let y := if plan then {h with pensions := (taxable:Int)} else {h with iraDistributions := (taxable:Int)}
  let early := Early.Withdrawal.mk (if plan then .employeePlan else .ira) q.birth x.received taxable 0 q.relief
  let r ← Personal.calculate {p with base := {p.base with household := y}, withdrawal := some early}
  return ⟨qualifiedTransfer x,lastDay x,twelveSeparate x,keep,taxable,x.deposited-keep,mandatoryCents x,r⟩

def changeJobs (deposited late : Nat) : Remittance :=
  let x : Transfer := {origin := .employee,toIRA := true,direct := false,received := ⟨2025,5,9⟩,
                       redeposited := ⟨2025,7,8+late⟩,gross := 10000,deposited := deposited}
  ⟨forOwner 42,⟨1983,2,2⟩,x,.ordinary,true,true⟩
def moveIRA (direct : Bool) (priorDay : Nat) : Remittance :=
  let z := changeJobs 10000 0
  {z with transfer := {z.transfer with origin := .traditional,direct := direct,
                                       previousIndirectIRAReceipt := some ⟨2024,5,priorDay⟩}}
def loan (l : Bool) : Remittance :=
  let z := changeJobs 10000 0
  let last := if l then Date.mk 2026 10 15 else Date.mk 2026 4 15
  let x := {z.transfer with
                           origin := .annuity403b,qualifiedLoanOffsetReturnDeadline := some last,
                           redeposited := ⟨2026,5,6⟩}
  {z with transfer := x}
end TaxLaw.Retirement
