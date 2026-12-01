import TaxLaw.CheckCaliforniaWarrantExpense
import TaxLaw.CheckCaliforniaService

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure DirectedWarrant where
  sectionIssuedUnder : String
  selectedOfficer : ExecutingOfficer
  countyOfRealProperty : String
  deriving Repr, ToJson, FromJson

structure ExecutionDirections where
  officerPermitted : Bool
  warrantLevyAndSaleFollowExecutionWritRulesAndEffect : Bool
  recordForConstructiveNoticeIn : Option String
  deriving Repr, DecidableEq, ToJson

def directionsRun (p : Account) (x : DirectedWarrant) : Outcome ExecutionDirections :=
  ordinaryWhen (x.sectionIssuedUnder == warrantSource p)
    ⟨properOfficer p x.selectedOfficer,true,if p == .stateProperty then some x.countyOfRealProperty else none⟩

def directionsLaw (p : Account) (x : DirectedWarrant) : Outcome ExecutionDirections → Prop :=
  effectLaw (warrantSource p = x.sectionIssuedUnder) fun d =>
    (d.officerPermitted ↔ mayExecute p x.selectedOfficer) ∧
    d.warrantLevyAndSaleFollowExecutionWritRulesAndEffect ∧
    ∀ county, d.recordForConstructiveNoticeIn = some county ↔ p = .stateProperty ∧ x.countyOfRealProperty = county

theorem directions_agrees (p : Account) (x : DirectedWarrant) (y : Outcome ExecutionDirections) :
    directionsRun p x = y ↔ directionsLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,d⟩
    rw [ExecutionDirections.mk.injEq, bool_equivalence _ a, officer_agrees,option_iff_some]
    by_cases hp : p = .stateProperty <;> simp [hp]

def directingWarrant (p : Account) : Rule :=
  rule (directionsLaw p) (directionsRun p) (directions_agrees p) ⟨warrantSource p,.marshal,"Yolo"⟩

structure StateClaims where
  account : Account
  taxDue : Nat
  interestDue : Nat
  penaltiesDue : Nat
  otherAmountsSecuredByLien : Nat
  existingLien : Bool
  residentialDwelling : Bool
  controllerDirectedSaleUnderGov14735Chapter : Bool
  deriving Repr, ToJson, FromJson

inductive StateWarrantPower where
  | ftbOrAuthorizedRepresentativeMayCollectAndEnforce (collectCents : Nat) (enforceLien : Bool)
  | dgsMustIssueForLienAndAllSecuredAmounts (cents : Nat)
  deriving Repr, DecidableEq, ToJson

def stateWarrantRun (postponed : Bool) (x : StateClaims) : Outcome StateWarrantPower :=
  let total := x.taxDue + x.interestDue + x.penaltiesDue
  if postponed then
    ordinaryWhen (x.account == .stateProperty && x.residentialDwelling && x.existingLien &&
      x.controllerDirectedSaleUnderGov14735Chapter) (.dgsMustIssueForLienAndAllSecuredAmounts
      (total + x.otherAmountsSecuredByLien))
  else ordinaryWhen (x.account == .income && (total > 0 || x.existingLien))
    (.ftbOrAuthorizedRepresentativeMayCollectAndEnforce total x.existingLien)

def stateWarrantLaw (postponed : Bool) (x : StateClaims) : Outcome StateWarrantPower → Prop :=
  if postponed then
    effectLaw (x.existingLien ∧ x.account = .stateProperty ∧ x.controllerDirectedSaleUnderGov14735Chapter ∧
      x.residentialDwelling) fun r =>
      r = .dgsMustIssueForLienAndAllSecuredAmounts
        (x.otherAmountsSecuredByLien + x.penaltiesDue + x.interestDue + x.taxDue)
  else effectLaw (x.account = .income ∧
    (x.existingLien ∨ x.taxDue ≠ 0 ∨ x.interestDue ≠ 0 ∨ x.penaltiesDue ≠ 0)) fun r =>
    r = .ftbOrAuthorizedRepresentativeMayCollectAndEnforce (x.penaltiesDue + x.taxDue + x.interestDue) x.existingLien

theorem stateWarrant_agrees (postponed : Bool) (x : StateClaims) (y : Outcome StateWarrantPower) :
    stateWarrantRun postponed x = y ↔ stateWarrantLaw postponed x y := by
  cases postponed <;> simp only [stateWarrantRun,stateWarrantLaw,Bool.false_eq_true,↓reduceIte]
  all_goals apply effect_agrees
  all_goals first | (intro r; grind) | (simp; grind)

def stateExecution (postponed : Bool) : Rule :=
  rule (stateWarrantLaw postponed) (stateWarrantRun postponed) (stateWarrant_agrees postponed)
    ⟨if postponed then .stateProperty else .income,44000,880,440,300,true,postponed,postponed⟩

structure PostponementExpense where
  warrantIssuedUnder : String
  priorLienCents : Nat
  dgsIssuanceCents : Nat
  dgsRecordingCents : Nat
  dgsEnforcementCents : Nat
  deriving Repr, ToJson, FromJson

def augmentedRun (x : PostponementExpense) : Outcome Nat :=
  ordinaryWhen (x.warrantIssuedUnder == "3201")
    (x.priorLienCents + x.dgsIssuanceCents + x.dgsRecordingCents + x.dgsEnforcementCents)

def augmentedLaw (x : PostponementExpense) : Outcome Nat → Prop :=
  effectLaw (x.warrantIssuedUnder = "3201") fun n =>
    x.priorLienCents ≤ n ∧
      n - x.priorLienCents = x.dgsIssuanceCents + x.dgsRecordingCents + x.dgsEnforcementCents

theorem augmented_agrees (x : PostponementExpense) (y : Outcome Nat) :
    augmentedRun x = y ↔ augmentedLaw x y := by
  apply effect_agrees
  · simp
  · intro n; omega

def augmentedLien : Rule := rule augmentedLaw augmentedRun augmented_agrees ⟨"3201",45000,400,200,3400⟩

theorem same_officer_different_warrants :
    directionsRun .stateProperty ⟨"3201",.californiaHighwayPatrol,"Yolo"⟩ =
      .ordinary ⟨false,true,some "Yolo"⟩ ∧
    directionsRun .income ⟨"19231",.californiaHighwayPatrol,"Yolo"⟩ =
      .ordinary ⟨true,true,none⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
