import TaxLaw.API
import TaxLaw.VersionExamples
import TaxLaw.ReviewCatalogue
import TaxLaw.SectionReviews
import TaxLaw.StatutorySources
import TaxLaw.StatutoryExperiment

open Lean TaxLaw.API
open TaxLaw.StatutoryExperiment (typedWitness)

private def assess (key : String) (experiment : Option String := none) : Except String Json := do
  let name ← exampleName key
  let some (version, _) := versionExamples.find? (·.2 == name)
    | throw ("No statutory version for " ++ key)
  let some entry := TaxLaw.StatutorySources.records.find? (·.anchor.key == version)
    | throw ("No edition comparison for " ++ version)
  let some req := samples.lookup name | throw ("Missing original facts for " ++ version)
  let evidence ← entry.review
  let questions ← evidence.getObjValAs? (List TaxLaw.StatutoryQuestion.Issue) "questions"
  if let some i := experiment then
    let some index := i.toNat? | throw "Expected a zero-based question number."
    let some question := questions[index]? | throw "No question with this index."
    return ← TaxLaw.StatutoryExperiment.edited (toJson req) question
  let rows ← TaxLaw.StatutoryExperiment.rows (← evaluate req)
  let results ← TaxLaw.StatutoryExperiment.results req rows questions
  let site := TaxLaw.StatutoryCases.sites.find? (·.anchor.key == version)
  let status := match site with
    | none => "unresolved"
    | some s => if s.omissions.isEmpty then "withinStatedScope" else "partial"
  return Json.mkObj [("version", toJson version), ("year", toJson 2025),
    ("originalSample", toJson name), ("status", toJson status),
    ("questionMethod", toJson "GPT-6-Luna proposed edits and predictions. GPT-6.1-Terra drafted readings from the text and observations without the predictions. These notes concern the original example and have no external legal signoff."),
    ("sourceReview", evidence), ("observations", toJson results),
    ("sectionReview", toJson ((TaxLaw.SectionReviews.lookup version).map (·.describe))),
    ("textComparison", toJson (TaxLaw.ReviewedTexts.reports.find? (·.anchor.key == version))),
    ("statutoryReading", toJson (site.map (·.describe)))]

private def experimentWitnesses : Except String Json := do
  let names := Std.HashMap.ofList versionExamples
  let requests := Std.HashMap.ofList samples
  let mut rows := #[]
  for entry in TaxLaw.StatutorySources.records do
    let k := entry.anchor.key
    let some sample := names[k]? | throw ("Missing statutory version " ++ k)
    let some request := requests[sample]? | throw ("Missing statutory example " ++ sample)
    let data ← entry.review
    let groups ← data.getObjValAs? (List TaxLaw.StatutoryQuestion.Issue) "questions"
    let proofs ← TaxLaw.StatutoryExperiment.witnesses k (toJson request) groups
    rows := rows.push (k, proofs)
  return toJson rows

private def followUps (key : String) : Except String (List TaxLaw.ReviewEvidence.Site) :=
  match exampleName key with
  | .error msg => .error msg
  | .ok name =>
    if versionExamples.any (·.2 == name) then
      .ok (TaxLaw.ReviewCatalogue.sites.filter (·.sample == name))
    else .error ("No version example for " ++ key)

private def namedFollowUp (action key : String) (position claim : Option String) :
    Except String Json :=
  match followUps key with
  | .error msg => .error msg
  | .ok sites => match position with
    | none => .ok (toJson (sites.map (·.describe)))
    | some i => TaxLaw.ReviewEvidence.named sites action i claim

/-- The executable reads a single complete JSON line on standard input.
    No real return, error log or account information is written to disk. -/
def main (args : List String) : IO Unit := do
  let reply ← match args with
    | ["examples"] => IO.ofExcept examples
    | ["template"] => pure <| toJson (samples.map Prod.fst)
    | ["versions"] => pure (toJson versionExamples)
    | ["assess", key] => IO.ofExcept (assess key)
    | ["experiment", key, index] => IO.ofExcept (assess key (some index))
    | ["experiment-witnesses"] => IO.ofExcept experimentWitnesses
    | ["section-reviews"] => pure (toJson (TaxLaw.SectionReviews.entries.map (·.describe)))
    | ["assess"] => pure (toJson (TaxLaw.StatutoryCases.sites.map (·.anchor.key)))
    | ["assessments"] => pure (toJson (TaxLaw.StatutoryCases.sites.map (·.describe)))
    | ["assessment-witnesses"] => do
      let rows ← TaxLaw.StatutoryCases.sites.mapM fun s => do
        let value ← IO.ofExcept (TaxLaw.StatutoryCheck.evaluate [s] (s.input s.rule.sample) true)
        pure (s.anchor.key, value)
      pure (toJson rows)
    | ["reviews"] => pure (toJson (TaxLaw.ReviewCatalogue.sites.map (·.describe)))
    | ["reviews", key] => IO.ofExcept (namedFollowUp "reviews" key none none)
    | ["review-witnesses"] => do
      let rows ← TaxLaw.ReviewCatalogue.sites.mapM fun s => do
        let value ← IO.ofExcept (TaxLaw.ReviewEvidence.evaluate [s] (s.input s.rule.sample) true)
        pure (s.address, value)
      pure (toJson rows)
    | [action, key, position] | [action, key, position, _] =>
      unless ["template", "example", "witness"].contains action do
        throw (IO.userError "Use template, example or witness KEY POSITION [CLAIM].")
      IO.ofExcept (namedFollowUp action key (some position) args[3]?)
    | ["template", key] | ["example", key] | ["witness", key] =>
      let name ← IO.ofExcept (exampleName key)
      let some req := samples.lookup name | throw (IO.userError ("Unknown example " ++ name))
      if args == ["template", key] then pure (toJson req)
      else
        let result ← IO.ofExcept (evaluate req)
        if args == ["example", key] then pure (toJson result)
        else pure (Json.mkObj [("source", toJson (typedWitness 0 req result)),("result", toJson result)])
    | ["witnesses"] => do
      let witnesses ← samples.zipIdx.mapM fun ((key, req),i) => do
        let result ← IO.ofExcept (evaluate req)
        pure (key,i,typedWitness i req result)
      pure (toJson witnesses)
    | ["calc"] | ["witness"] =>
      let line ← (← IO.getStdin).getLine
      let json ← IO.ofExcept (Json.parse line)
      if (json.getObjVal? "statute").isOk then
        IO.ofExcept (TaxLaw.SectionReviews.evaluate json (args == ["witness"]))
      else if (json.getObjVal? "review").isOk then
        IO.ofExcept (TaxLaw.ReviewEvidence.evaluate TaxLaw.ReviewCatalogue.sites json (args == ["witness"]))
      else
        let req ← IO.ofExcept (parse json)
        let result ← IO.ofExcept (evaluate req)
        if args == ["calc"] then pure (toJson result)
        else pure (Json.mkObj [("source", toJson (typedWitness 0 req result)),("result", toJson result)])
    | _ => throw (IO.userError "Use versions, assess [KEY], section-reviews, experiment KEY INDEX, examples, reviews [KEY], template, example, witness or calc.")
  IO.println reply.compress
