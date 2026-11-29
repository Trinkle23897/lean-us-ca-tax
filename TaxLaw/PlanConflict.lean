import TaxLaw.PensionAssets

namespace TaxLaw.EmployeePlan
open Lean SourceReading
open California (Date)

inductive Conduct where
  | property | loan | service | planAssetUse | selfDeal | personalConsideration | none
  deriving DecidableEq, Repr, ToJson, FromJson

structure Conflict where
  conduct : Conduct
  fiduciary : Bool
  employeeOrganizationEmployerOrProvider : Bool
  relatedFamilyOrOfficer : Bool
  employerOrRelatedControlBP : Nat
  relatedShareWageOrVentureBP : Nat
  transactionExempt : Bool
  onlyActingAsFiduciary : Bool
  participantOwnerOrBeneficiaryOfDisqualifiedIRA : Bool
  maximumGivenOrReceivedAtStart : Nat
  maximumGivenOrReceivedAtPeak : Nat
  serviceExcessInstead : Option (Nat × Nat)
  day : Date
  deficiencyMailed : Option Date
  taxAssessed : Option Date
  reversedAndMadeWhole : Option Date
  deriving Repr, ToJson, FromJson
def disqualified (c : Conflict) :=
  c.fiduciary || c.employeeOrganizationEmployerOrProvider || c.relatedFamilyOrOfficer ||
    c.employerOrRelatedControlBP ≥ 5000 || c.relatedShareWageOrVentureBP ≥ 1000
def proscribed (c : Conflict) :=
  disqualified c && !c.transactionExempt &&
    match c.conduct with
    | .selfDeal | .personalConsideration => c.fiduciary
    | .none => false
    | _ => true
def liable (c : Conflict) :=
  proscribed c && !c.onlyActingAsFiduciary && !c.participantOwnerOrBeneficiaryOfDisqualifiedIRA
def earliest (a : Option Date) (b : Date) :=
  if (a.getD b).stamp < b.stamp then a.getD b else b
def periodEnd (c : Conflict) : Option Date :=
  let last := Date.mk 2025 12 31
  let ds := [c.deficiencyMailed,c.taxAssessed,c.reversedAndMadeWhole]
  if ds.any (fun d => d.any fun t => t.stamp ≤ last.stamp) then some (ds.foldr earliest last) else none
def due4975 (c : Conflict) : Nat × Nat :=
  let endDate := periodEnd c
  let active := c.day.year ≤ 2025 && endDate.all (fun x => x.year == 2025)
  let amounts := c.serviceExcessInstead.getD (c.maximumGivenOrReceivedAtStart,c.maximumGivenOrReceivedAtPeak)
  let second := endDate.any fun d => c.reversedAndMadeWhole.all fun t => t.stamp > d.stamp
  if liable c && active then (15*amounts.1,if second then 100*amounts.2 else 0) else (0,0)
def prohibited : Article "US:4975" := ⟨direct proscribed due4975⟩
theorem owner_protected (x : Conflict) (h : x.participantOwnerOrBeneficiaryOfDisqualifiedIRA) :
    due4975 x = (0,0) := by simp [due4975,liable,h]

-- §408(e)(2),(4) owner only. Deemed distribution *for this IRA*.
-- A pledge and loss of status must not be added together.
inductive Breach where | disqualifyingTransaction | pledge (value : Nat) | neither
  deriving DecidableEq, Repr, ToJson, FromJson
def deemed (breach : Breach) (marketAtOpen : Nat) (event : Date) : Nat × Date :=
  match breach with
  | .disqualifyingTransaction => (marketAtOpen,⟨event.year,1,1⟩)
  | .pledge v => (v,event)
  | .neither => (0,event)
theorem separate_contract (a f : Nat) (d : Date) :
    (deemed (.pledge a) f d).1 = a ∧
    deemed .disqualifyingTransaction f d = (f,⟨d.year,1,1⟩) := by simp [deemed]

structure AccountLoss where
  input : Personal.Input
  dateBorn : Date
  eventOn : Date
  act : Breach
  marketJanuary1 : Nat
  accountValueAtEvent : Nat
  exception : Early.Relief
  verifiedOwnerChargeSeparatelyEstablishedPretaxNoSubsequentEarnings : Bool
  deriving Repr, ToJson, FromJson
structure OwnerLoss where
  noLongerAnIRA : Bool
  treatedAsPaid : Nat
  on : Date
  owner : Personal.Output
  deriving Repr, ToJson
def lose (q : AccountLoss) : Except String OwnerLoss := do
  let x := q.input
  if !q.verifiedOwnerChargeSeparatelyEstablishedPretaxNoSubsequentEarnings ||
      !Retirement.resident x || !Retirement.validDates x q.dateBorn q.eventOn then
    throw "Use one established IRA-owner transaction with zero basis, separate balances and a reviewed determination of any exemption."
  if let .pledge v := q.act then
    if v > q.accountValueAtEvent then throw "Collateral cannot exceed account value."
  let (n,day) := deemed q.act q.marketJanuary1 q.eventOn
  let h := {x.base.household with iraDistributions := (n:Int)}
  let early := Early.Withdrawal.mk .ira q.dateBorn day n 0 q.exception
  let r ← Personal.calculate {x with withdrawal := some early, base := {x.base with household := h}}
  return ⟨q.act == .disqualifyingTransaction,n,day,r⟩
def caught (security : Bool) : AccountLoss :=
  ⟨Retirement.forOwner 59,⟨1966,2,3⟩,⟨2025,9,5⟩,
   if security then .pledge 15000 else .disqualifyingTransaction,100000,100000,.ordinary,true⟩
end TaxLaw.EmployeePlan
