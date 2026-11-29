import TaxLaw.DomicilePanel
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

structure Parties where
  executorOrAdministrator : Bool
  ancillary : Bool
  annexedAndExecutorQualifiedElsewhere : Bool
  controllerOrDesignatedReciprocal : Bool
  didOrMayTakeCountedInterest : Bool
def isExecutor (v : Parties) :=
  v.executorOrAdministrator && !v.ancillary && !v.annexedAndExecutorQualifiedElsewhere
def sendNotice (v : Parties) :=
  isExecutor v || v.ancillary || v.controllerOrDesignatedReciprocal || v.didOrMayTakeCountedInterest
def definitions : Article "CA:13830" :=
  ⟨direct (fun _ : Parties × Place => true) (fun (z,a) => (isExecutor z,sendNotice z,placeIn a))⟩
def whoHeard : Article "CA:13830.5" :=
  ⟨direct sendNotice (fun _ => ("reasonable notice","hearing"))⟩
def federalEvidence : Article "CA:13830.7" :=
  ⟨direct (fun practicable : Bool => practicable) (fun _ => "use prevailing federal civil evidence rules")⟩
def reciprocalLaws (v : Domicile) := dispute v && (v.everyLawSimilar || v.compatiblePowersAndActualBindingAgreement)
def accepting : Article "CA:13830.13" := ⟨direct (fun _ => true) reciprocalLaws⟩

-- Aggregate dates are verified. Use last receipt for expiration,
-- first proper refusal's own elapsed days to test timely rejection.
structure Dispute where
  caseLaw : Domicile
  officialOrExecutorNotifiedAllRegisteredWithReceipts : Bool
  daysFromActionInCA : Option Nat
  daysSinceLastReceipt : Nat
  executorSentRejectionToAllAt : Option Nat
  election : Date
  asOf : Date
  compromiseReached : Bool
  agreementImpossible : Bool
  fullyConstituted : Option Date
  decided : Option Date
  deriving Repr, ToJson, FromJson
def entered (t : Dispute) :=
  reciprocalLaws t.caseLaw && t.officialOrExecutorNotifiedAllRegisteredWithReceipts &&
  t.daysFromActionInCA.all (· ≤ 60) && t.asOf.stamp ≥ t.election.stamp
def objected (u : Dispute) := u.executorSentRejectionToAllAt.any (· ≤ 40)
def accepted (t : Dispute) := entered t && !objected t && t.daysSinceLastReceipt > 40
def mustArbitrate (t : Dispute) :=
  accepted t && !t.compromiseReached && (t.agreementImpossible || t.asOf.stamp ≥ (later t.election 12).stamp)
def makePanel (others : Nat) :=
  if others == 1 then "each side names one, those two appoint a third"
  else "agree on three outside states, each names one"
inductive State where
  | outside | rejected | awaitExecutors | settlement | negotiations | boardRequired
  | boardHearing | finalForDeathTax | expired
  deriving Repr, DecidableEq, ToJson
def progress (d : Dispute) : State :=
  if !entered d then .outside
  else if objected d then .rejected
  else if !accepted d then .awaitExecutors
  else if d.compromiseReached then .settlement
  else if !mustArbitrate d then .negotiations
  else match d.fullyConstituted with
    | none => .boardRequired
    | some v =>
      let endDate := later v 12
      if within d.decided endDate then .finalForDeathTax
      else if endDate.stamp < d.asOf.stamp then .expired else .boardHearing
def soleProcedure (z : Dispute) := accepted z && progress z != .expired
def electing : Article "CA:13830.1" := ⟨direct entered (fun y => (progress y,soleProcedure y))⟩
def earlySettlement : Article "CA:13830.2" :=
  ⟨direct (fun a : Dispute × Compromise => accepted a.1 && validAgreement a.2)
    (fun t => (t.2.agreedCAWithChargesCents,topUp t.2))⟩
def sendPanel : Article "CA:13830.3" := ⟨direct accepted mustArbitrate⟩
def members : Article "CA:13830.4" :=
  ⟨direct mustArbitrate (fun t => (makePanel t.caseLaw.otherClaimants,"board selects chair"))⟩
def finalOrExpires : Article "CA:13830.8" :=
  ⟨direct mustArbitrate (fun v => (progress v == .finalForDeathTax,progress v == .expired))⟩
def settleBeforeEnd : Article "CA:13830.11" :=
  ⟨direct (fun z : Bool × Compromise => z.1 && validAgreement z.2)
    (fun (_,s) => (s.submitted.isSome,s.agreedCAWithChargesCents,topUp s))⟩
theorem election_loses_force (d : Dispute) (h : objected d || progress d == .expired) :
    soleProcedure d = false := by
  simp only [soleProcedure,accepted,Bool.or_eq_true] at *; rcases h with h|h <;> simp_all
end TaxLaw.Legacy
