import TaxLaw.StatutoryQuestion
import TaxLaw.API

namespace TaxLaw.StatutoryExperiment
open Lean StatutoryQuestion

/-- Compare the original leaf before editing. Object keys and array indices
    come from the exact example. Missing paths are errors, never defaults. -/
def replaceLeaf (root : Json) (p : Probe) : List String → Except String Json
  | [] => do
    unless root == p.before && root != p.change do throw "Stale change in the statutory question"
    match root, p.change with
    | .bool _, .bool _ => pure p.change
    | .num _, .num _ => pure p.change
    | _, _ => throw "Change must preserve the type of a Boolean or number"
  | key :: rest => do
    match root with
    | .obj fields =>
      let old ← root.getObjVal? key
      return .obj (fields.insert key (← replaceLeaf old p rest))
    | .arr xs =>
      let some index := key.toNat? | throw "Expected an array index"
      let some old := xs[index]? | throw "Index outside the input"
      return .arr (xs.set! index (← replaceLeaf old p rest))
    | _ => throw "Invalid path in the statutory question"

def edited (input : Json) (q : Issue) : Except String Json := do
  let some p := q.probe | throw "This question has no single-field test"
  unless (p.expected == "same" || p.expected == "different") && p.path.length > 2 &&
      p.path.getLast? != some "context" do throw "Invalid statutory probe"
  replaceLeaf input p p.path

def rows (answer : API.Answer) : Except String (Array Json) := do
  let result ← ((← (toJson answer).getObjVal? "effect").getObjVal? "result")
  let [(_,values)] := (← result.getObj?).toList | throw "Expected one statutory result"
  (← values.getObjVal? "v").getArr?

def target (answers : Array Json) (position claim : Nat) : Except String Json := do
  let some row := answers[position]? | throw "Target position missing"
  let some cell := (← row.getArr?)[claim]? | throw "Target claim missing"
  return cell

def after (input : Json) : Except String (Array Json) := do
  rows (← API.evaluate (← API.parse input))

/-- A bad original address fails the audit. A changed input may be refused
    by the original evaluator. Keep the refusal distinct from a contrary
    observation or a change at another position. -/
def observe (input : Json) (before : Array Json) (q : Issue) : Except String Observation := do
  let some p := q.probe | return .noTest
  let sample ← edited input q
  let original ← target before q.position p.claim
  match after sample with
  | .error why => return .rejected why
  | .ok changed =>
    if changed.size != before.size then return .rejected "The changed case has a different position count"
    match target changed q.position p.claim with
    | .error why => return .rejected why
    | .ok current =>
      let mut affected := #[]
      for i in [:before.size] do
        if before[i]! != changed[i]! then affected := affected.push i
      let matched := (p.expected == "different") == (original != current)
      return .compared matched original current affected

def results (input : API.Request) (original : Array Json) (groups : List Issue) :
    Except String (List Observation) := groups.mapM (observe (toJson input) original)

/-- With two or more reset lots, the kernel can get stuck on the
    well-founded recursion in List.mergeSort. Produce an equality by
    rewriting the sort, then decide the complete typed answer as usual. -/
def typedWitness (i : Nat) (request : API.Request) (result : API.Answer) : String := Id.run do
  let code := API.witness i request result
  let .businessCreditsWithholdOnPaymentsLaw _ _
    (.textBusinessCreditsWithholdOnPayments ⟨.shortBorrow, some true, .securityClosings (.shortBorrow p)⟩)
    := request | return code
  let recent := (BusinessCreditsLaw.matchingLots p).filter (fun lot => !Markets.laterYear lot.acquired p.opened)
  if recent.length < 2 then return code
  let proof := r#"by
  let x := match inputIDX with
    | .businessCreditsWithholdOnPaymentsLaw _ _
      (.textBusinessCreditsWithholdOnPayments {question := .securityClosings (.shortBorrow p), ..}) => p
    | _ => TaxLaw.BusinessCreditsLaw.partialShort false
  change some (TaxLaw.API.Answer.topic (.businessCreditsWithholdOnPaymentsLaw
    (.textBusinessCreditsWithholdOnPayments (.effect (.securityClosings
      (TaxLaw.CodeConstructionLaw.decidePlan ⟨"US:1233", TaxLaw.BusinessCreditsLaw.shortSaleParagraphs x⟩)))))) = some expectedIDX
  have order := Eq.refl (((TaxLaw.BusinessCreditsLaw.matchingLots x).filter
    (fun lot => !TaxLaw.Markets.laterYear lot.acquired x.opened)).mergeSort
      (TaxLaw.BusinessCreditsLaw.earlierShortLot x.identifiedArbitrage))
  conv at order => rhs; cbv
  simp only [TaxLaw.BusinessCreditsLaw.shortSaleParagraphs, TaxLaw.BusinessCreditsLaw.characterizeShort]
  rw [order]
  decide +kernel
"#
  return code.replace "by decide +kernel\n" (proof.replace "IDX" (toString i))

/-- Emit typed kernel checks of successful edited inputs. Generation can
    be distributed across independent files by version and question. -/
def witnesses (key : String) (input : Json) (groups : List Issue) :
    Except String (Array (Nat × String)) := do
  let mut proofs := #[]
  for (q,i) in groups.zipIdx do
    unless q.probe.isSome do continue
    let editedInput ← edited input q
    let .ok x := API.parse editedInput | continue
    let .ok result := API.evaluate x | continue
    let namespaceName := "Experiment.«" ++ key ++ "»"
    let code := "namespace " ++ namespaceName ++ "\n" ++ typedWitness i x result ++
      "end " ++ namespaceName ++ "\n"
    proofs := proofs.push (i, code)
  return proofs

end TaxLaw.StatutoryExperiment
