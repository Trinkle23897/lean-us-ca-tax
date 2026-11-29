import TaxLaw.FeeAppropriation
namespace TaxLaw.EnforcementFee
open Lean
open California (Date)
open California.Statute (plusDays)

structure Debt where
  part : Part
  delinquentCentsStillUnpaid : Nat
  warnedOfCollectionAndFeeByFTB : Bool
  mailed : Date
  imposition : Date
  deriving FromJson, ToJson, Repr

def warned (d : Debt) :=
  collectionPart d.part && d.delinquentCentsStillUnpaid > 0 &&
    d.warnedOfCollectionAndFeeByFTB && operativeMail d.mailed && d.imposition.valid &&
    d.mailed.stamp ≤ d.imposition.stamp

theorem collection_terms (d : Debt) :
    warned d = true ↔ collectionPart d.part ∧ d.delinquentCentsStillUnpaid > 0 ∧
      d.warnedOfCollectionAndFeeByFTB ∧ d.mailed.valid ∧ d.mailed.stamp ≥ 19920915 ∧
      d.imposition.valid ∧ d.mailed.stamp ≤ d.imposition.stamp := by
  simp [warned,operativeMail,and_assoc]

structure Demand where
  part : Part
  requiredReturn : Bool
  formalLegalDemandMailedByFTB : Bool
  mailed : Date
  legalDeadline : Option Date
  effectiveFiling : Option Date
  filingRecordEstablished : Bool
  imposition : Date
  deriving FromJson, ToJson, Repr

def nominal (x : Demand) := plusDays 25 x.mailed
def demanded (x : Demand) :=
  filingPart x.part && x.requiredReturn && x.formalLegalDemandMailedByFTB &&
    operativeMail x.mailed && x.imposition.valid && x.mailed.stamp ≤ x.imposition.stamp
def missed (x : Demand) (last : Date) :=
  last.stamp < x.imposition.stamp && x.effectiveFiling.all (fun d => last.stamp < d.stamp)

-- Separate missing deadline or filing evidence from no filing.
def expired (x : Demand) : Option Bool :=
  if !demanded x || x.imposition.stamp ≤ (nominal x).stamp then some false
  else do
    let last ← x.legalDeadline
    if !last.valid || last.stamp < (nominal x).stamp then none
    else if last.stamp ≥ x.imposition.stamp then some false
    else if !x.filingRecordEstablished || !x.effectiveFiling.all Date.valid then none
    else some (missed x last)

theorem day_twenty_five (x : Demand) (h : x.imposition.stamp ≤ (nominal x).stamp) :
    expired x = some false := by simp [expired,h]

theorem late_only (x : Demand) (q : expired x = some true) :
    demanded x ∧ x.filingRecordEstablished ∧
      ∃ last, x.legalDeadline = some last ∧ last.valid ∧ (nominal x).stamp ≤ last.stamp ∧
        last.stamp < x.imposition.stamp ∧
        (∀ d, x.effectiveFiling = some d → last.stamp < d.stamp) := by
  cases k : x.legalDeadline with
  | none => simp [expired,k] at q
  | some u =>
    simp [expired,k] at q
    generalize (nominal x).stamp = earliest at *
    split at q
    · simp at q
    · split at q
      · simp at q
      · split at q
        · simp at q
        · split at q
          · simp at q
          · cases e : x.effectiveFiling <;> simp_all [missed] <;> grind

-- Public Collection Procedure Manual 4.1.6.1 and 4.2.6.1.
-- For personal accounts the manual redacts a balance threshold.
-- It cannot be reconstructed from the published fees.
structure Processing where
  personalCollectionAccount : Bool
  actionTaken : Bool
  finalNoticeExpired : Bool
  earlierFeeOnSameOpenAccount : Bool
  remainingOperationalCriteriaEstablished : Option Bool
  deriving FromJson, ToJson, Repr

def authorized (s : Processing) :=
  if !s.actionTaken || (s.personalCollectionAccount &&
    (!s.finalNoticeExpired || s.earlierFeeOnSameOpenAccount)) then some false
  else s.remainingOperationalCriteriaEstablished

theorem no_duplicate (q : Processing) (pit : q.personalCollectionAccount)
    (ongoing : q.earlierFeeOnSameOpenAccount) : authorized q = some false := by
  simp [authorized,pit,ongoing]

theorem cannot_supply_redacted_fact (q : Processing)
    (unknown : q.remainingOperationalCriteriaEstablished = none) :
    authorized q ≠ some true := by simp [authorized,unknown]

def cost (trigger : Option Bool) (schedule : Option Amounts) (filing : Bool) :=
  trigger.bind fun on => if on then
    schedule.map (fun amount => if filing then amount.filing else amount.collection)
  else some 0

theorem charged_only (trigger : Option Bool) (budget : Option Amounts) (kind : Bool)
    (p : 0 < dollars) (billed : cost trigger budget kind = some dollars) :
    trigger = some true ∧ ∃ a, budget = some a ∧ dollars = (if kind then a.filing else a.collection) := by
  unfold cost at billed
  cases trigger with
  | none => contradiction
  | some active => cases active <;> simp_all <;> grind
end TaxLaw.EnforcementFee
