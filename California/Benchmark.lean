import California.Examples

/-! Assumptions for Lexifina's *public synthetic* households only. Never use
    this adapter to infer state facts on a person's actual return. -/
namespace California.Benchmark
open TaxCode.Individual Lean

def simulate (h : Household) : Except String Combined := do
  let age := max h.head.age ((h.spouse.map Person.age).getD 0)
  let children := h.dependents.filter fun d =>
    d.monthsWithTaxpayer ≥ 7 && qualifyingAge d age
  let business := h.seIncome - A.halfSeTax h
  let earnings := h.wages + business
  let investments := h.taxableInterest + h.taxExemptInterest + h.ordinaryDividends +
    pos (h.shortTermGains + h.longTermGains)
  let earned : EarnedClaim := {
    earned := earnings, investments := investments.toNat, daysInCalifornia := 365,
    qualifyingChildren := children.length, childUnderSix := children.any (·.age < 6),
    compensation := h.wages.toNat }
  let care : Care := {
    persons := (h.dependents.filter (·.age < 13)).length, expenses := h.childCareExpenses.toNat,
    ownEarnings := (earnings-h.wagesSpouse).toNat, jointSpouseEarnings := h.wagesSpouse.toNat }
  let b : Option BusinessAMT :=
    if h.seIncome = 0 then none
    else some {grossReceipts := h.seIncome.natAbs + 100000, taxableBusinessIncome := business}
  let separate := h.filing == .mfs
  let c : Facts := {
    residence := .resident, items := {propertyPaid := h.stateLocalTaxes.toNat},
    preferences := {business := b},
    claims := if separate then {} else {earned := some earned, care := some care} }
  if !separate then return ← calculate ⟨2025, [], h, c, none, none⟩
  -- Assume spouse has adopted the same elections; no MFS couple inference.
  let fed := form1040 h
  let itemizedFed := form1040With {electItemize := some true} h
  let usChoice := toJson fed == toJson itemizedFed
  let caChoice := decide ((itemized h c.items fed.agi).forRegular > standard h false 0)
  calculate ⟨2025, [], h, c, some usChoice, some caChoice⟩

end California.Benchmark

open California Lean TaxCode.Individual
def main (args : List String) : IO Unit := do
  let [inp, out] := args | throw (IO.userError "Expected public inputs and output file")
  let households : Array Household ← IO.ofExcept <| fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile inp)))
  if households.size != 5000 then throw (IO.userError "Only the public h2000 + x3000 cohort")
  if toJson households[3084]! != toJson Examples.household1085 then
    throw (IO.userError "Wrong reference household")
  let results ← households.mapM (fun h => IO.ofExcept (Benchmark.simulate h))
  IO.FS.writeFile out (toJson results).compress
