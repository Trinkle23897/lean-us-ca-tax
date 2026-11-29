import TaxLaw.BodyLanguage
namespace TaxLaw.LiteralLaw
open Lean
inductive AmendmentText where | uponPetition | uponPetitioner | onPetition
  deriving Repr,ToJson,FromJson,DecidableEq
def AmendmentText.words : AmendmentText → String
  | .uponPetition => "upon the petition"
  | .uponPetitioner => "upon the petitioner"
  | .onPetition => "on the petition"
inductive FormLaw where
  | simple (every refund repeatsClaim : Bool)
  | petition (agency : Agency) (wording : AmendmentText)
  | sales | income
  deriving Repr,ToJson,FromJson,DecidableEq
def writingRequirement (every refund repeats : Bool) :=
  (if every then "Every" else "The") ++ " claim" ++ (if refund then " for refund or credit" else "") ++
  " shall be in writing and shall state the specific grounds upon which " ++
  (if repeats then "the claim" else "it") ++ " is founded."
def onBehalf := "A claim filed for or on behalf of a class of taxpayers shall do all of the following:"
def collective (letters : Bool) : List String :=
  [(if letters then "(a)" else "(1)") ++ " Be accompanied by written authorization from each taxpayer sought to be included in the class.",
   (if letters then "(b)" else "(2)") ++ " Be signed by each taxpayer or taxpayer’s authorized representative.",
   (if letters then "(c)" else "(3)") ++ " State the specific grounds on which the claim is founded."]
def FormLaw.text : FormLaw → List String
  | .simple a b c => [writingRequirement a b c]
  | .sales => ["(a) " ++ writingRequirement true false true,"(b) " ++ onBehalf] ++ collective false
  | .income => ["Every claim for refund shall be in writing, shall be signed by the taxpayer or the taxpayer’s authorized representative, and shall state the specific grounds upon which it is founded. " ++ onBehalf] ++ collective true
  | .petition agency w => ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the " ++ agency.text ++ " issues its order or decision " ++ w.words ++ " for redetermination."]
def FormLaw.amend : FormLaw → Bool | .petition .. => true | _ => false
def FormLaw.hasClass : FormLaw → Bool | .sales | .income => true | _ => false
structure ClassEvidence where
  proposed : List Nat
  writtenConsents : List Nat
  signedPersonallyOrByAgent : List Nat
  deriving Repr,ToJson,FromJson
def ClassEvidence.finished (m : ClassEvidence) :=
  m.proposed.all (fun i => m.writtenConsents.contains i && m.signedPersonallyOrByAgent.contains i)
theorem all_members (q : ClassEvidence) :
    q.finished ↔ ∀ i ∈ q.proposed, i ∈ q.writtenConsents ∧ i ∈ q.signedPersonallyOrByAgent := by
  simp [ClassEvidence.finished]
structure GroundRecord where
  written : Bool
  specificGrounds : Bool
  taxpayerOrRepresentativeSigned : Bool
  members : Option ClassEvidence
  addingGrounds : Bool
  dateBeforeOrderOrDecision : Bool
  deriving Repr,ToJson,FromJson
structure FormDecision where
  meetsExpressContentTerms : Bool
  mayAddGroundsHere : Option Bool
  deriving Repr,DecidableEq,ToJson
def goodRecord (x : GroundRecord) := !x.members.any (·.proposed.isEmpty)
def contentOk (w : FormLaw) (x : GroundRecord) :=
  x.written && x.specificGrounds && (w != .income || x.taxpayerOrRepresentativeSigned) &&
    (!w.hasClass || x.members.all ClassEvidence.finished)
def amendOk (w : FormLaw) (x : GroundRecord) :=
  if w.amend && x.addingGrounds then some x.dateBeforeOrderOrDecision else none
def filedForm (w : FormLaw) (x : GroundRecord) : Option FormDecision :=
  if goodRecord x then some ⟨contentOk w x,amendOk w x⟩ else none
def FormTerms (w : FormLaw) (x : GroundRecord) (y : FormDecision) : Prop :=
  goodRecord x ∧
  (y.meetsExpressContentTerms ↔ x.written ∧ x.specificGrounds ∧
    (w = .income → x.taxpayerOrRepresentativeSigned) ∧
    (w.hasClass → ∀ m ∈ x.members, ∀ i ∈ m.proposed,
      i ∈ m.writtenConsents ∧ i ∈ m.signedPersonallyOrByAgent)) ∧
  (y.mayAddGroundsHere = if w.amend ∧ x.addingGrounds then some x.dateBeforeOrderOrDecision else none)
theorem form_criteria (w : FormLaw) (x : GroundRecord) (y : FormDecision) :
    filedForm w x = some y ↔ FormTerms w x y := by
  have cl : x.members.all ClassEvidence.finished ↔
      ∀ m ∈ x.members, ∀ i ∈ m.proposed, i ∈ m.writtenConsents ∧ i ∈ m.signedPersonallyOrByAgent := by
    cases x.members <;> simp [all_members]
  have bo : contentOk w x ↔ x.written ∧ x.specificGrounds ∧
      (w = .income → x.taxpayerOrRepresentativeSigned) ∧
      (w.hasClass → ∀ m ∈ x.members, ∀ i ∈ m.proposed, i ∈ m.writtenConsents ∧ i ∈ m.signedPersonallyOrByAgent) := by
    simp [contentOk,cl]; grind
  unfold FormTerms;rw [←bo];cases y
  simp only [filedForm,amendOk,Bool.and_eq_true]
  split <;> grind
def formReading (w : FormLaw) : Reading GroundRecord FormDecision :=
  ⟨w.text,filedForm w,FormTerms w,form_criteria w⟩
end TaxLaw.LiteralLaw
