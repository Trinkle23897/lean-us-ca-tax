import TaxLaw.StateCompromise
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

-- Voluntary uniform act v. election procedure. Distinct board size,
-- sanction and interest limits. Incidence is death-tax domicile only.
structure Panel where
  caseLaw : Domicile
  writtenVoluntaryAllSelect : Bool
  members : Nat
  votesYes : Nat
  deriving Repr, ToJson, FromJson
def oddPanel (p : Panel) :=
  similarStates p.caseLaw && p.writtenVoluntaryAllSelect && p.members % 2 == 1
def majority (p : Panel) := p.votesYes ≤ p.members && p.members < 2*p.votesYes
def bindingOn (p : Panel) (forDeathTax : Bool) := oddPanel p && majority p && forDeathTax
def voluntaryBoard : Article "CA:13820" := ⟨direct (fun _ => true) oddPanel⟩
def partiesToBeHeard : Article "CA:13820.1" :=
  ⟨direct (fun z : Panel × Bool => oddPanel z.1 && z.2)
    (fun _ => ("reasonable notice","be heard, present evidence, examine and cross-examine"))⟩
def domicileFinal : Article "CA:13820.3" :=
  ⟨direct (fun q : Panel × Bool => oddPanel q.1) (fun (p,d) => bindingOn p d)⟩
def panelDecides : Article "CA:13820.4" :=
  ⟨direct (fun q : Panel × Bool => oddPanel q.1)
    (fun (p,subpoena) => if subpoena then 0 < p.votesYes && p.votesYes ≤ p.members else majority p)⟩
theorem no_other_binding (p : Panel) : bindingOn p false = false := by simp [bindingOn]

structure Compel where
  signedByAnyMember : Bool
  failedToObey : Bool
  boardApplicationToCourtOfRecord : Bool
  orderViolated : Bool
def courtRemedy (uniform : Bool) (v : Compel) :=
  v.signedByAnyMember && v.failedToObey && (!uniform || (v.boardApplicationToCourtOfRecord && v.orderViolated))
def boardPowers (uniform : Bool) := direct (fun q : Bool × Compel => q.1)
    (fun v => ("oaths, evidence, subpoenas, attendance, production, commissions",courtRemedy uniform v.2))
def subpoena : Article "CA:13820.2" := ⟨boardPowers true⟩
def electionSubpoena : Article "CA:13830.6" := ⟨boardPowers false⟩

inductive Picks where | agreement | domicileSuperior | taxAuthorities | probate
  deriving DecidableEq, Repr, ToJson
def whoFixes (uniform agreed allOfficialsAgree : Bool) : Picks :=
  if agreed then .agreement else if uniform then .domicileSuperior else
  if allOfficialsAgree then .taxAuthorities else .probate
def awardProcess (uniform : Bool) := direct (fun _ : Bool × Bool => true)
  (fun (membersAndRequiredOthers,taxAgreed) =>
       (whoFixes uniform membersAndRequiredOthers taxAgreed,"estate administration expense"))
def voluntaryPay : Article "CA:13820.8" := ⟨awardProcess true⟩
def electionPay : Article "CA:13830.9" := ⟨awardProcess false⟩
def communicate (uniform : Bool) := direct (fun q : Bool × Nat => q.1)
  (fun v => ("file determination and record with assessor in domicile and other claiming states",
      v.2+1,uniform))
def copyRecord : Article "CA:13820.5" := ⟨communicate true⟩ -- include agreement
def copyDecision : Article "CA:13830.10" := ⟨communicate false⟩

-- Exact single interval with a verified annual day-count convention.
def capInterest (uniform : Bool) (owed days yearDays interest penalty : Nat) :=
  let ceiling := DRD.ratio ((if uniform then 10 else 12)*days) (100*yearDays) owed
  if uniform then min ceiling interest+penalty else min ceiling (interest+penalty)
def chargeLimit (uniform : Bool) := direct (fun v : Bool × Nat × Nat × Nat × Nat × Nat => v.1 && v.2.2.2.1 > 0)
   (fun (_,q,d,y,i,p) => capInterest uniform q d y i p)
def tenInterest : Article "CA:13820.6" := ⟨chargeLimit true⟩
def twelveCombined : Article "CA:13830.12" := ⟨chargeLimit false⟩
theorem distinct_caps (d y p : Nat) :
    capInterest true 100000 d y 0 p = p ∧ capInterest false 100000 d y 0 p ≤ p := by
  simp [capInterest]; omega
end TaxLaw.Legacy
