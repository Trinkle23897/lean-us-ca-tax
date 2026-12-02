import TaxLaw.Households

open TaxCode.Individual Lean

structure Worksheet where
  id : String
  status : Filing
  age : Nat
  spouseAge : Nat
  blind : Bool
  children : Nat
  childAge : Nat
  wages : Int
  interest : Int
  dividends : Int
  shortGain : Int
  longGain : Int
  benefits : Int
  profit : Int
  loan : Int
  tips : Int
  ot : Int
  car : Int
  salt : Int
  hsaPaid : Nat
  hsaDraw : Nat
  medical : Nat
  deriving FromJson

def householdFor (c : Worksheet) : Household :=
  { filing := c.status, head := ⟨c.age,c.blind⟩,
    spouse := if c.status == .mfj then some { age := c.spouseAge } else none,
    dependents := List.replicate c.children { age := c.childAge },
    wages := c.wages, taxableInterest := c.interest,
    ordinaryDividends := c.dividends, qualifiedDividends := c.dividends,
    shortTermGains := c.shortGain, longTermGains := c.longGain,
    socialSecurity := c.benefits, seIncome := c.profit, studentLoanInterest := c.loan,
    qualifiedTips := c.tips, qualifiedOvertime := c.ot, carLoanInterest := c.car,
    stateLocalTaxes := c.salt }

def report (c : Worksheet) : Except String Json := do
  let commercial : Option California.BusinessAMT :=
    if c.profit == 0 then none else some ⟨c.profit.toNat,c.profit,0⟩
  let hsa : Option TaxLaw.HSA.Account :=
    if c.hsaPaid + c.hsaDraw == 0 then none
    else some ⟨List.replicate 12 .individual, c.hsaPaid, 0, 0, c.hsaDraw,
               c.medical, c.medical, 0⟩
  let ca := { California.Examples.owner.california with preferences := {business := commercial} }
  let x : TaxLaw.Personal.Input :=
    { base := { California.Examples.owner with
                household := householdFor c, federalItemize := some (c.salt > 0),
                californiaItemize := some false, california := ca },
      hsa, elections := { childPolicy := .schedule8812 } }
  let t ← TaxLaw.Personal.calculate x
  let r := t.federal.line
  let rows := [("6b",r.taxableSocialSecurity), ("11b",r.agi), ("12e",r.deduction),
    ("s1a_deductions",r.belowTheLine), ("qbi_deduction",r.qbiDeduction),
    ("14",r.deduction+r.belowTheLine+r.qbiDeduction), ("15",r.taxableIncome),
    ("16",r.regularTax), ("19",r.ctc+r.odc), ("21",r.nonrefundableCredits),
    ("22",r.incomeTaxAfterCredits), ("23",r.totalTax-r.incomeTaxAfterCredits),
    ("24",r.totalTax), ("27a",r.eitc), ("28",r.actc), ("32",r.refundableCredits),
    ("amt",r.amt), ("med",r.additionalMedicare), ("niit",r.niit)]
  return Json.mkObj (("id",toJson c.id) :: rows.map fun (k,v) => (k,toJson v))

def readJson {α} [FromJson α] (path : String) : IO α := do
  let s ← IO.FS.readFile path
  IO.ofExcept (Json.parse s >>= fromJson?)

def main (args : List String) : IO Unit := do
  match args with
  | ["returns",path] =>
    let facts ← readJson (α := Array Worksheet) path
    for x in facts do
      match report x with
      | .ok answer => IO.println answer.compress
      | .error message => throw (IO.userError (x.id ++ " " ++ message))
  | ["tables",path] =>
    let endpoints ← readJson (α := Array (Nat × Filing × Int)) path
    for (table, status, dollars) in endpoints do
      if table == 0 then IO.println (C.line16Tax status dollars)
      else IO.println (D.eicTable (table-1) (status == .mfj) dollars)
  | _ => throw (IO.userError "expected returns|tables and a JSON file")
