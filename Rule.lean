import California.Bridges

open Lean California.Statute

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Usage: Rule.lean QUERY.json")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let .ok inquiry := fromJson? (α := Inquiry) j | throw (IO.userError "Invalid rule inquiry")
  if toJson inquiry != j then throw (IO.userError "Invalid fields")
  IO.println (← IO.ofExcept (inquire inquiry)).compress
