import TaxLaw.MailedDemand
namespace TaxLaw.EnforcementFee
open Lean
open California (Date)
open SourceReading

inductive Remedy where
  | criminal | additionalNonpaymentPenalty | realPropertyNotice | realPropertyLevy | article19201 | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure ISR where
  sharedResponsibilityAssessment : Bool
  noticeAndDemand : Bool
  individualFailedToPayTimely : Bool
  remedyToCollectThisPenalty : Remedy
  deriving Repr, FromJson, ToJson

structure Protection where
  dueOnDemand : Bool
  part102AndCivilNoticeRequired : Bool
  integrateExistingProtocols : Bool
  proposedRemedyBarredBy61025 : Bool
  deriving Repr, ToJson, DecidableEq

def nonpaymentRemedy : Remedy → Bool
  | .criminal | .additionalNonpaymentPenalty | .realPropertyNotice | .realPropertyLevy => true
  | _ => false

def process (x : ISR) : Protection :=
  let isPenalty := x.sharedResponsibilityAssessment
  let remedy := x.remedyToCollectThisPenalty
  ⟨isPenalty && x.noticeAndDemand,isPenalty,isPenalty,
    isPenalty && (remedy == .article19201 || (x.individualFailedToPayTimely && nonpaymentRemedy remedy))⟩

theorem nonpayment_restrictions (x : ISR) (k : x.sharedResponsibilityAssessment)
    (failure : x.individualFailedToPayTimely) :
    (process x).dueOnDemand = x.noticeAndDemand ∧ (process x).part102AndCivilNoticeRequired ∧
    (process x).integrateExistingProtocols ∧
    ((process x).proposedRemedyBarredBy61025 ↔ x.remedyToCollectThisPenalty ≠ .other) := by
  simp [process,k,failure]; cases x.remedyToCollectThisPenalty <;> simp [nonpaymentRemedy]

theorem no_article_one (x : ISR) (k : x.sharedResponsibilityAssessment)
    (r : x.remedyToCollectThisPenalty = .article19201) :
    (process x).proposedRemedyBarredBy61025 := by simp [process,r,k]

def restrictions : Article "CA:61025" := ⟨direct ISR.sharedResponsibilityAssessment process⟩
def remedy (r : Remedy) : ISR := ⟨true,true,true,r⟩

-- Lack of a §61025 bar never confers authority to collect.
-- Likewise, recovery fees must be distinguished from the underlying
-- tax, interest and penalties, which have their own interest rules.
structure Incidents where
  kind : Class
  exempt23701 : Bool
  debt : Option Debt
  processing : Option Processing
  demand : Option Demand
  deriving Repr, FromJson, ToJson

def collection (s : Incidents) (practical : Bool) : Option Nat :=
  if s.exempt23701 then some 0 else match s.debt with
  | none => some 0
  | some d =>
    let useFee := if !warned d then some false
                  else if practical then s.processing.bind authorized else some true
    cost useFee (applicable s.kind d.imposition) false

def filing (s : Incidents) : Option Nat :=
  if s.exempt23701 then some 0 else match s.demand with
  | none => some 0
  | some d => cost (expired d) (applicable s.kind d.imposition) true

def total (a b : Option Nat) := a.bind (fun n => b.map (n + ·))

structure Estimate where
  collectionUnderStatute : Option Nat
  collectionAfterProcedure : Option Nat
  filingEnforcement : Option Nat
  totalIfProcedureEstablished : Option Nat
  collectingAsTaxAvailable : Option Bool
  interestOnTheseFees : Nat
  deriving ToJson, DecidableEq, Repr

def collectable (c f : Option Nat) :=
  if c.any (· > 0) || f.any (· > 0) then some true
  else (total c f).map (fun _ => false)

def estimate (s : Incidents) :=
  let collect := collection s true
  let enforce := filing s
  let due := total collect enforce
  Estimate.mk (collection s false) collect enforce due (collectable collect enforce) 0

def ask (s : Incidents) : Except String Estimate := do
  if let some d := s.debt then
    unless d.mailed.valid && d.imposition.valid && d.mailed.stamp ≤ d.imposition.stamp do
      throw "Mailed notice and assessment must be in order"
  if let some d := s.demand then
    unless d.mailed.valid && d.imposition.valid && d.mailed.stamp ≤ d.imposition.stamp &&
        d.effectiveFiling.all Date.valid && d.legalDeadline.all Date.valid do
      throw "Check formal demand, filing and imposition dates"
  return estimate s

def zero : Estimate := ⟨some 0,some 0,some 0,some 0,some false,0⟩

theorem exempt_both (s : Incidents) (free : s.exempt23701) : estimate s = zero := by
  simp [estimate,filing,collection,free,collectable,total,zero]

theorem fee_debt (s : Incidents) : (estimate s).interestOnTheseFees = 0 ∧
    ((estimate s).collectingAsTaxAvailable = some true ↔
      (∃ c, collection s true = some c ∧ 0 < c) ∨ (∃ f, filing s = some f ∧ 0 < f)) := by
  cases h : collection s true <;> cases g : filing s <;> simp [estimate,collectable,total,h,g] <;> omega

def feesHere : Article "CA:19254" :=
  ⟨checked (fun _ => true) Incidents.exempt23701 estimate (fun _ => zero) estimate
      (by intro s _; split <;> simp_all [exempt_both])⟩

-- Mail on June 1. An independently established legal deadline is
-- supplied, including any applicable weekend or holiday extension.
def assess (corp : Bool) (d : Date) : Incidents :=
  let part := if corp then Part.corporate11 else .pit10
  ⟨if corp then .corporateLLC else .individual,false,
   some ⟨part,1000000,true,⟨2025,5,1⟩,d⟩,some ⟨!corp,true,true,false,some true⟩,
   some ⟨part,true,true,⟨2025,6,1⟩,some ⟨2025,6,26⟩,none,true,d⟩⟩

def sample (fy : Nat) (corp : Bool) : Incidents :=
  assess corp (match fy with | 2024 => ⟨2025,6,30⟩ | _ => ⟨fy,7,1⟩)

def oneYear := sample 2025 false

def unestablished := {oneYear with processing := some ⟨true,true,true,false,none⟩}
def alreadyCharged := {oneYear with processing := some ⟨true,true,true,true,none⟩}
def organization := {oneYear with exempt23701 := true}
def filed (day : Nat) :=
  {oneYear with demand := oneYear.demand.map (fun (v : Demand) => {v with effectiveFiling := some ⟨2025,6,day⟩})}

set_option maxRecDepth 10000 in
theorem practical_charges :
    (estimate unestablished).totalIfProcedureEstablished = none ∧
    (estimate alreadyCharged).totalIfProcedureEstablished = some 131 ∧
    (estimate (filed 26)).totalIfProcedureEstablished = some 362 ∧
    (estimate (filed 27)).totalIfProcedureEstablished = some 493 := by decide +kernel
end TaxLaw.EnforcementFee
