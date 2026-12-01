import TaxLaw.CheckCaliforniaService
import TaxLaw.Procedure

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck
open Procedure (months)

def recordWhen {E} (here valid : Bool) (missing : String) (result : E) : Outcome E :=
  if !here then .outside else if valid then .ordinary result else .needs missing

def recordLaw {E} (here valid : Prop) (missing : String) (describe : E → Prop) : Outcome E → Prop
  | .outside => ¬here
  | .needs s => here ∧ ¬valid ∧ s = missing
  | .ordinary r => here ∧ valid ∧ describe r
  | .special _ => False

theorem record_agrees {E} {p q : Prop} {a b : Bool} {m : String} {e : E} {d : E → Prop}
    (ha : a = true ↔ p) (hb : b = true ↔ q) (hd : ∀ v, e = v ↔ d v) (y : Outcome E) :
    recordWhen a b m e = y ↔ recordLaw p q m d y := by
  cases a <;> cases b <;> cases y <;> simp_all [recordWhen,recordLaw,eq_comm]

inductive DeadlineTask where
  | requiredReturn | requiredReport | paymentOfPrincipal | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ProclamationCase where
  account : Account
  task : DeadlineTask
  stateOfEmergencyProclaimedByGovernor : Bool
  issued : Date
  areasInProclamation : List String
  personInArea : String
  firstDayAfterEmergency : Option Date
  decision : Date
  existingDue : Date
  proposedDue : Date
  agencyIssuedExtensionForThisTaskToProposedDate : Bool
  deriving Repr, ToJson, FromJson

structure AreaExtension where
  latestThreeMonthDate : Date
  mayGrantProposal : Bool
  extendedWithoutIndividualRequest : Bool
  deriving Repr, DecidableEq, ToJson

def grantable (x : ProclamationCase) : Bool :=
  x.issued.stamp ≤ x.decision.stamp && x.decision.stamp < (months x.issued 12).stamp &&
  !x.firstDayAfterEmergency.any (fun d => d.stamp ≤ x.decision.stamp) &&
  x.existingDue.stamp < x.proposedDue.stamp && x.proposedDue.stamp ≤ (months x.existingDue 3).stamp

def grantWindow (x : ProclamationCase) : Prop :=
  x.proposedDue.stamp ≤ (months x.existingDue 3).stamp ∧ x.existingDue.stamp < x.proposedDue.stamp ∧
  x.issued.stamp ≤ x.decision.stamp ∧ x.decision.stamp < (months x.issued 12).stamp ∧
  ∀ d, x.firstDayAfterEmergency = some d → x.decision.stamp < d.stamp

theorem grantWindow_agrees (x : ProclamationCase) : grantable x = true ↔ grantWindow x := by
  unfold grantable grantWindow
  cases x.firstDayAfterEmergency <;> simp <;> grind

def disasterRun (p : Account) (x : ProclamationCase) : Outcome AreaExtension :=
  let here := x.account == p && x.task != .other && x.stateOfEmergencyProclaimedByGovernor &&
    x.areasInProclamation.contains x.personInArea && x.decision.year == 2025
  let dates := x.issued.valid && x.existingDue.valid && x.proposedDue.valid && x.decision.valid &&
    !x.firstDayAfterEmergency.any (fun d => !d.valid || d.stamp ≤ x.issued.stamp)
  recordWhen here dates "Proclamation, emergency-end, decision and due dates"
    ⟨months x.existingDue 3,grantable x,grantable x && x.agencyIssuedExtensionForThisTaskToProposedDate⟩

def disasterLaw (p : Account) (x : ProclamationCase) : Outcome AreaExtension → Prop :=
  let here := x.account = p ∧ x.decision.year = 2025 ∧ x.stateOfEmergencyProclaimedByGovernor ∧
    x.personInArea ∈ x.areasInProclamation ∧
    (x.task = .requiredReport ∨ x.task = .requiredReturn ∨ x.task = .paymentOfPrincipal)
  let dates := x.decision.valid ∧ x.issued.valid ∧ x.proposedDue.valid ∧ x.existingDue.valid ∧
    ∀ d, x.firstDayAfterEmergency = some d → d.valid ∧ x.issued.stamp < d.stamp
  recordLaw here dates "Proclamation, emergency-end, decision and due dates" fun r =>
    r.latestThreeMonthDate = months x.existingDue 3 ∧
    (r.mayGrantProposal ↔ grantWindow x) ∧
    (r.extendedWithoutIndividualRequest ↔ x.agencyIssuedExtensionForThisTaskToProposedDate ∧ grantWindow x)

theorem disaster_agrees (p : Account) (x : ProclamationCase) (y : Outcome AreaExtension) :
    disasterRun p x = y ↔ disasterLaw p x y := by
  apply record_agrees
  · cases x.task <;> simp <;> grind
  · cases x.firstDayAfterEmergency <;> simp <;> grind
  · rintro ⟨d,a,b⟩
    rw [AreaExtension.mk.injEq, bool_equivalence _ a, bool_equivalence _ b]
    simp only [Bool.and_eq_true,grantWindow_agrees]
    grind

def disasterProposal (p : Account) : ProclamationCase :=
  ⟨p,.requiredReturn,true,⟨2024,7,16⟩,["A"],"A",none,⟨2025,7,15⟩,⟨2025,7,31⟩,⟨2025,10,31⟩,true⟩

def disasterExtension (p : Account) : Rule :=
  rule (disasterLaw p) (disasterRun p) (disaster_agrees p) (disasterProposal p)

theorem declaration_and_extension_limits :
    let x := disasterProposal .sales
    disasterRun .sales x = .ordinary ⟨⟨2025,10,31⟩,true,true⟩ ∧
    grantable {x with firstDayAfterEmergency := some x.decision} = false ∧
    grantable {x with decision := ⟨2025,7,16⟩} = false ∧
    grantable {x with proposedDue := ⟨2025,11,1⟩} = false := by decide +kernel

end TaxLaw.CheckCalifornia
