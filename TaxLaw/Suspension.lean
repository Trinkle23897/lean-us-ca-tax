import TaxLaw.Ending
import TaxLaw.Home

namespace TaxLaw.CompanyLife
open California SourceReading Lean

inductive Entity where
  | taxableCorporation | stateTribalOrForeignLLC | other
  deriving DecidableEq, ToJson, FromJson, Repr

structure Taxpayer where
  form : Entity
  domestic : Bool
  actuallyRegisteredOrQualified : Bool
  deriving ToJson, FromJson, Repr

def reachable (x : Taxpayer) :=
  x.form != .other && (x.domestic || x.actuallyRegisteredOrQualified)

def entities : Article "CA:23305.5" := ⟨direct (fun e : Entity => e != .other)
  (fun e => if e == .stateTribalOrForeignLLC then "Articles include organization. Tax includes §§17941–42, former §§23091–92."
    else "Corporation subject to this chapter.")⟩
def actualQualification : Article "CA:23301.6" := ⟨direct (fun t => !t.domestic) reachable⟩

inductive Default where
  | returnOrEarlyDebt (closed : Date)
  | demandedOrArticle7 (due : Date)
  | missingRequiredReturn
  | section23775
  deriving ToJson, FromJson, Repr

def monthEnd (d : Date) (months : Nat) :=
  Procedure.months {d with day := 31} months

-- Requires an unpaid balance as of 6 p.m. local time at cutoff.
-- For §23301(a), verify the obligation is payable at the filing
-- date or by the fifteenth of the ninth month after year end.
def cutoff : Default → Option Date
  | .returnOrEarlyDebt d => some (monthEnd d 12)
  | .demandedOrArticle7 d => some (monthEnd d 11)
  | _ => none

structure Notice where
  correctPreliminaryNoticeMailed : Date
  dateCertain : Date
  deriving ToJson, FromJson, Repr

def timelyNotice (n : Notice) : Bool := Home.ordinal n.correctPreliminaryNoticeMailed+60 ≤ Home.ordinal n.dateCertain

structure CaseFile where
  taxpayer : Taxpayer
  reason : Default
  violationAtCutoffAndAction : Bool
  priorNotice : Option Notice
  transmittedToSecretary : Option Date
  deriving ToJson, FromJson, Repr

inductive Status where
  | undetermined | noAction | suspended (fromDate : Date) | forfeited (fromDate : Date)
  deriving DecidableEq, ToJson, Repr

def cause (c : CaseFile) :=
  reachable c.taxpayer && c.violationAtCutoffAndAction

-- If the agency date is earlier than the date certain or the
-- unpaid-through deadline, the packet needs legal review.
def status (c : CaseFile) : Status :=
  match c.transmittedToSecretary, c.priorNotice with
  | none, _ => .noAction
  | some d, some n =>
    if cause c && timelyNotice n && n.dateCertain.stamp ≤ d.stamp &&
       !(cutoff c.reason).any (fun day => day.stamp ≥ d.stamp)
    then if c.taxpayer.domestic then .suspended d else .forfeited d
    else .undetermined
  | _, _ => .undetermined

def since : Status → Option Date
  | .suspended d | .forfeited d => some d
  | _ => none

def exceptions := ["File for exempt status","Amend to perfect that application","Amend to set new name"]

def notices : Article "CA:21020" := ⟨direct (fun _ => true) timelyNotice⟩
def suspendForDebt : Article "CA:23301" := ⟨direct (fun c : CaseFile => (cutoff c.reason).isSome)
  (fun c => (cutoff c.reason,18,cause c,exceptions))⟩
def missingReturn : Article "CA:23301.5" := ⟨direct
  (fun c : CaseFile => match c.reason with | .missingRequiredReturn => true | _ => false)
  (fun c => (cause c,exceptions))⟩
def transmission : Article "CA:23302" := ⟨direct (fun _ => true)
  (fun c => (status c,"Secretary certificate prima facie. Bar transfer of CA realty while effective. Give §21020 notice also for §23304.1(d)."))⟩
def stillTaxed : Article "CA:23303" := ⟨direct (fun x : Bool × Bool => x.1 || x.2)
  (fun _ => "Taxable here on business or income during suspension or forfeiture.")⟩

theorem requires_actual_registration (x : Taxpayer) (foreign : x.domestic = false)
    (unregistered : x.actuallyRegisteredOrQualified = false) : reachable x = false := by
  simp [reachable,foreign,unregistered]

theorem on_transmission (c : CaseFile) (unsent : c.transmittedToSecretary = none) : status c = .noAction := by
  simp [status,unsent]

-- §§23304.1–23304.5. Disjoint routes for foreign nonfilers.
-- For day-of-qualification, revivor or relief, intraday order
-- controls. Use the status at the actual time of contracting.
inductive AtContract where
  | ordinary (underSuspensionOrForfeiture : Bool)
  | foreignUnqualifiedNoAccount (missedReturnYearStart : Option Date) (llc : Bool)
  | unqualifiedWithAccount (uncuredDemand : Option Date) (proper21020Notice : Bool)

def trigger (d : Date) : AtContract → Bool
  | .ordinary suspended => suspended
  | .foreignUnqualifiedNoAccount y llc => y.any (fun start =>
      d.stamp ≥ max start.stamp (if llc then 20140101 else 19910101))
  | .unqualifiedWithAccount mailed met => met &&
     mailed.any (fun n => Home.ordinal d > Home.ordinal n+60)

structure Contract where
  madeInCA : Bool
  entered : Date
  thenStatus : AtContract
  anotherParty : Bool
  effectiveRetroactiveCure : Bool

def challenge (x : Contract) :=
  x.madeInCA && trigger x.entered x.thenStatus && x.anotherParty && !x.effectiveRetroactiveCure

def demandDisclosure (x : Contract) := match x.thenStatus with
  | .unqualifiedWithAccount (some n) _ =>
      if trigger x.entered x.thenStatus then some (n,Statute.plusDays 61 n,"Name, number and noncompliance") else none
  | _ => none

def contractLaw : Article "CA:23304.1" := ⟨direct (fun _ => true)
   (fun p => (challenge p,demandDisclosure p))⟩

structure Court where
  suitByPartyInCompetentCourt : Bool
  reasonableOpportunityToCure : Bool
  courtFindsVoidable : Bool
  fullRestitution : Bool
  finalJudgment : Bool
  deriving ToJson, FromJson, Repr

def mustRescind (eligible : Bool) (c : Court) :=
  eligible && c.suitByPartyInCompetentCourt && c.reasonableOpportunityToCure &&
    c.courtFindsVoidable && c.fullRestitution

def rescinded (eligible : Bool) (c : Court) := mustRescind eligible c && c.finalJudgment
def rescission : Article "CA:23304.5" := ⟨direct (fun p : Contract × Court => challenge p.1)
  (fun p => (mustRescind true p.2,rescinded true p.2))⟩

theorem cannot_self_avoid (x : Contract) (self : x.anotherParty = false) :
    challenge x = false := by simp [challenge,self]

theorem restitution_first (c : Court) (v : Bool) (no : c.fullRestitution = false) :
    rescinded v c = false := by simp [rescinded,mustRescind,no]

end TaxLaw.CompanyLife
