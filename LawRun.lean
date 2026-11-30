import TaxLaw.API
import TaxLaw.VersionExamples

open Lean TaxLaw.API

/-- The executable reads a single complete JSON line on standard input.
    No real return, error log or account information is written to disk. -/
def main (args : List String) : IO Unit := do
  let reply ← match args with
    | ["examples"] => IO.ofExcept examples
    | ["template"] => pure <| toJson (samples.map Prod.fst)
    | ["versions"] => pure (toJson versionExamples)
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
      let req ← IO.ofExcept (Json.parse line >>= parse)
      let result ← IO.ofExcept (evaluate req)
      if args == ["calc"] then pure (toJson result)
      else pure (Json.mkObj [("source", toJson (witness 0 req result)),("result", toJson result)])
    | _ => throw (IO.userError "Use versions, examples, template [NAME|KEY], example NAME|KEY, witness [NAME|KEY] or calc.")
  IO.println reply.compress
