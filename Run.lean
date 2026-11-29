import California.Calculator

open Lean California.API

/-- Use sample names or a private local JSON file. Neither its contents nor
    the tax result is written to disk by this program. -/
def main (args : List String) : IO Unit := do
  let reply ← match args with
    | ["samples"] => pure (Json.mkObj (samples.map (fun p => (p.1, toJson p.2))))
    | ["example", name] =>
      let some req := samples.lookup name | throw (IO.userError "Unknown example")
      IO.ofExcept (evaluate req)
    | ["calc", file] =>
      let data ← IO.FS.readFile file
      let json ← IO.ofExcept (Json.parse data)
      IO.ofExcept (parse json >>= evaluate)
    | _ => throw (IO.userError "Usage: samples | example NAME | calc INPUT.json")
  IO.println reply.compress
