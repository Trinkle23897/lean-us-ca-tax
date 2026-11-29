import California

open California Lean

def refused : List (String × API.Request) :=
  [("unsupported year", .income {Examples.owner with year := 2026}),
   ("unresolved sourcing", .income {Examples.owner with unresolved := ["salary sourcing"]}),
   ("ISO federal unsupported", .income {Examples.owner with california := Examples.isoState.california}),
   ("uncoordinated MFS", .separate API.splitWorker {API.splitWorker with californiaItemize := some true}),
   ("paid tax mismatch", .income {Examples.exampleCase with california := Examples.resident 48980}),
   ("unknown QSBS status", .stock Examples.owner {Examples.stock with remainingConditionsVerified := false}),
   ("missed PTE", .annual 2025 [] (.pte true 100000 8000 3999)),
   ("invalid day", .annual 2025 [] (.sale (API.la ⟨2025,2,29⟩))),
   ("unknown jurisdiction", .annual 2025 [] (.sale
      {(API.la ⟨2025,7,1⟩) with location := .verifiedCity "Unknown" "Los Angeles"})),
   ("missing coverage months", .annual 2025 [] (.mandate 80000 61720 [])),
   ("impossible workdays", .annual 2025 [] (.workIncome 100000 false ⟨1000,700⟩))]

def refusalChecks : IO (List String) := do
  for (name, req) in refused do
    if (API.evaluate req).isOk then throw (IO.userError s!"Unexpectedly accepted {name}")
  let extra := (toJson (API.Request.income Examples.owner)).setObjVal! "additional" (toJson 1)
  if (API.parse extra).isOk then throw (IO.userError "Unexpected field accepted")
  if (Statute.inquire ⟨848,"RTC18152.1999",0,true, .incorporation "1202"⟩).isOk then
    throw (IO.userError "Alternative version accepted")
  return ["extra field", "incorrect statute version"] ++ refused.map Prod.fst

/-- Recheck the untrusted extractions at runtime and return all individual
    lookup rows to be compared with the independent public agency tables. -/
def main : IO Unit := do
  let refusedNames ← refusalChecks
  let counts ← IO.ofExcept Code.inspect
  let mut punctuation := 0
  for v in Code.sections Code.snapshot do
    if (v.body.map (fun b => Code.excess b.text)).sum != 0 then
      punctuation := punctuation + 1
  let mut cities : Array Json := #[]
  for c in Sales.publishedCities do
    let mut row := #[toJson c.county, toJson c.area]
    for q in [0:4] do
      let loc := Sales.Location.verifiedCity c.county c.area
      let some r := Sales.locationRate ⟨2025,3*q+1,1⟩ loc | throw (IO.userError "City lookup")
      row := row.push (toJson r)
    cities := cities.push (toJson row)
  let mut earned : Array Json := #[]
  for i in [0:658] do
    let start : Int := 50*i + 1
    let rates := (List.range 4).map (fun n => calEITC start start n)
    earned := earned.push (toJson (start :: (start+49) :: rates))
  let mut anchors : Array Json := #[]
  for c in Statute.clauses do
    anchors := anchors.push (toJson (c.version,c.block,c.rule.render))
  let mut results := []
  for (name, input) in API.samples do
    let request ← IO.ofExcept (API.parse (toJson input))
    results := (name, ← IO.ofExcept (API.evaluate request)) :: results
  IO.println (Json.mkObj [("counts", toJson counts), ("unbalanced_versions", toJson punctuation),
    ("cities", toJson cities), ("eitc", toJson earned), ("anchors", .arr anchors),
    ("examples", Json.mkObj results), ("rejections", toJson refusedNames)]).compress
