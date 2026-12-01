import TaxLaw.CheckAlternatives
import TaxLaw.FirstYearAnnualTax
import TaxLaw.ExemptRecognition

namespace TaxLaw.CheckFederalCaliforniaOrganizations
open Lean StatutoryCheck

open IncomeDeductionsLaw

structure Return where
  annualTaxDollars : Nat
  nominalDue : Option California.Date
  ftbMustSendReminder : Bool
  deriving Repr, ToJson, DecidableEq

def invoice (q : PrivilegeYear) (n : Nat) : Outcome Return :=
  .ordinary ⟨n, if n = 0 then none else some (Returns.fifteenth q.record.yearStart 3),
    definedFirm .llc q && q.record.designatedFinalReturn⟩

def ask : Outcome Return := .needs "Check entity status, dates and any cancellation or winding up."

def ownershipConsistent (q : PrivilegeYear) : Bool :=
  match q.record.entity with
  | .llc n _ _ => n == 1 || !q.military.any (·.soleArmedForcesMember)
  | _ => true

def assess (q : PrivilegeYear) :=
  if ownershipConsistent q then privilegeAmount .llc q else none

def collect (q : PrivilegeYear) :=
  inYear q.record.yearStart.year (liftAnswer (assess q) (invoice q) ask)

def Charge (q : PrivilegeYear) (n : Nat) : Prop :=
  ownershipConsistent q ∧ privilegeReady .llc q ∧
  ((definedFirm .llc q ∧ (holdsRegistration .llc q ∨ q.activity23101) ∧
    ¬privilegeRelief .llc q ∧ n = 800) ∨
   ((¬definedFirm .llc q ∨ (¬holdsRegistration .llc q ∧ ¬q.activity23101) ∨
     privilegeRelief .llc q) ∧ n = 0))

theorem amount_agrees (q : PrivilegeYear) (y : Outcome Return) :
    collect q = y ↔ thisYear q.record.yearStart.year (liftLaw (Charge q) (invoice q) ask) y := by
  by_cases h : q.record.yearStart.year = 2025
  · have ordinary : MembersLaw.firstPrivilege true (firstRegistrations q) = 800 := by
      simp [MembersLaw.firstPrivilege, firstRegistrations, h]
      grind
    have field : ∀ n, assess q = some n ↔ Charge q n := by
      intro n
      simp [Charge, assess, privilegeAmount, privilegeApplies, h, ordinary]
      grind
    exact year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ field)
  · simp [collect, thisYear, inYear, h, eq_comm]

def company := rule _ collect amount_agrees (openingBusiness .llc 2025)

def military (income : Nat) : PrivilegeYear :=
  let a := openingBusiness .llc 2025
  {a with
    record.entity := .llc 1 false false
    military := some ⟨true,.homelandOrCombatOrder,income,500000,600000,false⟩}

theorem first_year_and_deployed_limit :
    collect (openingBusiness .llc 2025) = .ordinary ⟨800,some ⟨2025,4,15⟩,false⟩ ∧
    collect (military 250000) = .ordinary ⟨0,none,false⟩ ∧
    collect (military 250001) = .ordinary ⟨800,some ⟨2025,4,15⟩,false⟩ ∧
    collect {(military 250000) with record.entity := .llc 2 false false} = ask :=
  by decide +kernel

/-- Recognition based on the IRS letter route under §23701(b).
    All status changes in this question affect the 2025 taxable year. -/
inductive Federal where
  | active | suspended | revoked
  deriving Repr, ToJson, FromJson, DecidableEq
structure Entity where
  nonprofitUnderAorDthroughGorW : Bool
  irc501cParagraph : Nat
  papersDelivered : TaxExempt.FederalPaper
  formedOrQualifiedHere : Bool
  inactiveAtReceipt : Bool
  activeAgainAtSOSAndFTB : Bool
  currentFederal : Federal
  notified : Bool
  deriving Repr, ToJson, FromJson
inductive Response where
  | awaitReactivation
  | acknowledge
  | mustNotify (cause : Federal)
  | suspend | revoke
  deriving Repr, DecidableEq, ToJson

def byLetter (x : Entity) :=
  x.nonprofitUnderAorDthroughGorW && [3,4,5,6,7,19].contains x.irc501cParagraph &&
    (x.papersDelivered == .individual || x.papersDelivered == .coveredGroup true)
def blocked (x : Entity) :=
  x.formedOrQualifiedHere && x.inactiveAtReceipt && !x.activeAgainAtSOSAndFTB

def status (x : Entity) : Outcome Response :=
  if !byLetter x then .outside
  else if blocked x then .special .awaitReactivation
  else if x.currentFederal == .active then .ordinary .acknowledge
  else if !x.notified then .special (.mustNotify x.currentFederal)
  else .ordinary (if x.currentFederal == .suspended then .suspend else .revoke)

def Papers (x : Entity) : Prop :=
  x.nonprofitUnderAorDthroughGorW ∧
  ((3 ≤ x.irc501cParagraph ∧ x.irc501cParagraph ≤ 7) ∨ x.irc501cParagraph = 19) ∧
  (x.papersDelivered = .individual ∨ x.papersDelivered = .coveredGroup true)

def Actions (x : Entity) (y : Outcome Response) : Prop :=
  (¬Papers x ∧ y = .outside) ∨ (Papers x ∧ (
    (blocked x ∧ y = .special .awaitReactivation) ∨
    (¬blocked x ∧ (
      (x.currentFederal = .active ∧ y = .ordinary .acknowledge) ∨
      (x.currentFederal ≠ .active ∧ ¬x.notified ∧ y = .special (.mustNotify x.currentFederal)) ∨
      (x.currentFederal = .suspended ∧ x.notified ∧ y = .ordinary .suspend) ∨
      (x.currentFederal = .revoked ∧ x.notified ∧ y = .ordinary .revoke)))))

theorem status_agrees (x : Entity) (y : Outcome Response) :
    status x = y ↔ Actions x y := by
  have h : byLetter x = true ↔ Papers x := by
    simp [byLetter,Papers]
    grind
  cases e : x.currentFederal <;> simp [status,Actions,← h,e] <;> grind

def school : Entity := ⟨true,3,.coveredGroup true,true,false,false,.revoked,true⟩
def nonprofit := rule _ status status_agrees school

theorem loss_mandatory_in_2025 :
    status school = .ordinary .revoke ∧
    status {school with notified := false} = .special (.mustNotify .revoked) ∧
    status {school with papersDelivered := .coveredGroup false} = .outside ∧
    status {school with inactiveAtReceipt := true} = .special .awaitReactivation :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaOrganizations
