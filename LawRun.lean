import TaxLaw.API
import TaxLaw.VersionExamples
import TaxLaw.ReviewCatalogue
import TaxLaw.StatutoryCases
import TaxLaw.StatutorySources

open Lean TaxLaw.API

private def assess (key : String) : Except String Json := do
  let name ← exampleName key
  let some (version, _) := versionExamples.find? (·.2 == name)
    | throw ("No statutory version for " ++ key)
  let some entry := TaxLaw.StatutorySources.records.find? (·.anchor.key == version)
    | throw ("No edition comparison for " ++ version)
  let site := TaxLaw.StatutoryCases.sites.find? (·.anchor.key == version)
  let status := match site with
    | none => "unresolved"
    | some s => if s.omissions.isEmpty then "withinStatedScope" else "partial"
  return Json.mkObj [("version", toJson version), ("year", toJson 2025),
    ("originalSample", toJson name), ("status", toJson status),
    ("sourceReview", ← entry.review), ("statutoryReading", toJson (site.map (·.describe)))]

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
        else pure (Json.mkObj [("source", toJson (witness 0 req result)),("result", toJson result)])
    | ["witnesses"] => do
      let witnesses ← samples.zipIdx.mapM fun ((key, req),i) => do
        let result ← IO.ofExcept (evaluate req)
        pure (key,i,witness i req result)
      pure (toJson witnesses)
    | ["calc"] | ["witness"] =>
      let line ← (← IO.getStdin).getLine
      let json ← IO.ofExcept (Json.parse line)
      if (json.getObjVal? "statute").isOk then
        IO.ofExcept (TaxLaw.StatutoryCheck.evaluate TaxLaw.StatutoryCases.sites json (args == ["witness"]))
      else if (json.getObjVal? "review").isOk then
        IO.ofExcept (TaxLaw.ReviewEvidence.evaluate TaxLaw.ReviewCatalogue.sites json (args == ["witness"]))
      else
        let req ← IO.ofExcept (parse json)
        let result ← IO.ofExcept (evaluate req)
        if args == ["calc"] then pure (toJson result)
        else pure (Json.mkObj [("source", toJson (witness 0 req result)),("result", toJson result)])
    | _ => throw (IO.userError "Use versions, assess [KEY], examples, reviews [KEY], template, example, witness or calc.")
  IO.println reply.compress
