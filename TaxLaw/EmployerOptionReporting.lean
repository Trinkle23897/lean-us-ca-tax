import TaxLaw.EstateTaxOnOptionIncome
namespace TaxLaw.MinimumLaw
open Lean
open California (Date)

/-- For §6039(c)(1), the corporation's characterization can itself
    trigger reporting. This does not establish eligibility under §421. -/
structure FilingEvent where
  optionKind : StockKind
  classifiedByLaw : Bool
  classifiedByCorporation : Bool
  corporateTransferOnExercise : Bool
  firstLegalTitleTransferRecordedByIssuerOrAgent : Bool
  grantDatePrice : Option Nat
  grantValue : Nat
  nonresidentAlien : Bool
  anyW2RequiredFromGrantYearThroughYearOfRelevantEvent : Bool
  completeClassificationAndTimingFor2025 : Bool
  deriving Repr, ToJson, FromJson

def knownOption (e : FilingEvent) := e.classifiedByLaw || e.classifiedByCorporation
def priceToReport (e : FilingEvent) := e.grantDatePrice.all (· < e.grantValue)
def nonresidentExempt (e : FilingEvent) :=
  e.nonresidentAlien && !e.anyW2RequiredFromGrantYearThroughYearOfRelevantEvent

inductive Form where
  | exercise3921 | transfer3922 | noReturn
  deriving DecidableEq, Repr, ToJson, FromJson

def filedForm (e : FilingEvent) : Form :=
  if !knownOption e || nonresidentExempt e then .noReturn
  else if e.optionKind == .incentive && e.corporateTransferOnExercise then .exercise3921
  else if e.optionKind == .purchase && priceToReport e &&
          e.firstLegalTitleTransferRecordedByIssuerOrAgent then .transfer3922
  else .noReturn

structure Reports where
  identifyStock : Bool
  form : Form
  giveStatement : Bool
  deriving DecidableEq, Repr, ToJson

def information (e : FilingEvent) : Option Reports :=
  if e.completeClassificationAndTimingFor2025 then
    let identify := knownOption e && e.optionKind == .purchase &&
                    priceToReport e && e.corporateTransferOnExercise
    let form := filedForm e
    some ⟨identify,form,form != .noReturn⟩
  else none

def CorporationRequired (e : FilingEvent) (v : Reports) :=
  let subject := e.classifiedByLaw ∨ e.classifiedByCorporation
  let covered := ¬e.nonresidentAlien ∨ e.anyW2RequiredFromGrantYearThroughYearOfRelevantEvent
  let purchase := subject ∧ e.optionKind = .purchase ∧
    (e.grantDatePrice = none ∨ ∃ n, e.grantDatePrice = some n ∧ n < e.grantValue)
  e.completeClassificationAndTimingFor2025 ∧
  (v.identifyStock ↔ purchase ∧ e.corporateTransferOnExercise) ∧
  (v.form = .exercise3921 ↔ subject ∧ covered ∧ e.optionKind = .incentive ∧ e.corporateTransferOnExercise) ∧
  (v.form = .transfer3922 ↔ purchase ∧ covered ∧ e.firstLegalTitleTransferRecordedByIssuerOrAgent) ∧
  (v.giveStatement ↔ v.form ≠ .noReturn)

theorem report_on_first_transfer (e : FilingEvent) (v : Reports) :
    information e = some v ↔ CorporationRequired e v := by
  have price : e.grantDatePrice = none ∨ (∃ n, e.grantDatePrice = some n ∧ n < e.grantValue) ↔
      priceToReport e := by cases h : e.grantDatePrice <;> simp [h,priceToReport]
  cases v with
  | mk t form b =>
    simp only [CorporationRequired, price, information, filedForm, nonresidentExempt, knownOption]
    cases e.optionKind <;> cases form <;> simp <;> grind

structure Due where
  statement : Date
  returnToIRS : Date
  attach1096 : Bool
  deriving DecidableEq, Repr, ToJson

def regularDue (p : Form × Bool) : Option Due :=
  if p.1 = .noReturn then none
  else some ⟨⟨2026,2,2⟩, if p.2 then ⟨2026,3,31⟩ else ⟨2026,3,2⟩, !p.2⟩

theorem due_after_weekend (p : Form × Bool) (v : Due) :
    regularDue p = some v ↔
    p.1 ≠ .noReturn ∧ Returns.following ⟨2026,1,31⟩ [] = some v.statement ∧
    Returns.following (if p.2 then ⟨2026,3,31⟩ else ⟨2026,2,28⟩) [] = some v.returnToIRS ∧
    v.attach1096 = !p.2 := by
  have a : Returns.following ⟨2026,1,31⟩ [] = some ⟨2026,2,2⟩ := by decide +kernel
  have b : Returns.following ⟨2026,2,28⟩ [] = some ⟨2026,3,2⟩ := by decide +kernel
  have c : Returns.following ⟨2026,3,31⟩ [] = some ⟨2026,3,31⟩ := by decide +kernel
  cases v
  obtain ⟨k,e⟩ := p
  cases e <;> simp [regularDue, a, b, c]

def transferToBroker (first : Bool) : FilingEvent :=
  ⟨.purchase,false,true,true,first,none,100,false,true,true⟩
def overseasIncentive (wages : Bool) : FilingEvent :=
  ⟨.incentive,true,true,true,false,some 100,100,true,wages,true⟩
end TaxLaw.MinimumLaw
