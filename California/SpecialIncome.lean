import California.Personal

namespace California
open TaxCode.Individual Lean

deriving instance FromJson, ToJson for Filing

/-- The amount over $2,700 is included separately in parental AGI. The
    second component goes on line 31, in addition to tax on that AGI. -/
-- RTC 17041
def parentElection (childIncome : Nat) : Option (Int × Int) :=
  if 1350 < childIncome && childIncome < 13500 then
    some (pos (childIncome - 2700 : Int), percent (min 1350 (childIncome - 1350 : Int)) 1)
  else none

structure ChildTax where
  unearned : Nat
  connectedDeductions : Nat
  siblingsNetUnearned : Nat
  parentFiling : Filing
  parentTaxable : Nat
  parentTaxWithout3803 : Nat
  deriving FromJson, ToJson, Repr

-- RTC 17041
def childTax (c : ChildTax) (f : Filing) (taxable : Int) (itemizing : Bool) :=
  let floor := if itemizing then max 2700 (1350 + c.connectedDeductions) else 2700
  let own := min (Int.ofNat (c.unearned - floor)) taxable
  let family := own + c.siblingsNetUnearned
  let additional := regularTax c.parentFiling (c.parentTaxable + family) - c.parentTaxWithout3803
  max (regularTax f taxable)
    (regularTax f (taxable-own) + portion (pos additional) (share own family))

theorem child_floor (c : ChildTax) (f : Filing) (ti : Int) (it : Bool) :
    regularTax f ti ≤ childTax c f ti it := by dsimp only [childTax]; omega

/-- FTB 3805P amounts after basis, exceptions, and any CA sourcing. -/
structure Early where
  retirement : Nat := 0
  simpleFirstTwoYears : Nat := 0
  education : Nat := 0
  msa : Nat := 0
  deriving FromJson, ToJson, Repr

-- RTC 17085
def distributionTaxes (e : Early) :=
  nearest (25 * (e.retirement : Int) + 60 * (e.simpleFirstTwoYears : Int)) 1000 +
    portion e.education 250 + portion e.msa 1250

/-- Totals after determination of eligible bases and carryovers. The first
    two numbers represent *business* credits subject to the aggregate cap. -/
structure Claims where
  earned : Option EarnedClaim := none
  care : Option Care := none
  rent : Rent := .noClaim
  family : FamilyCredit := .noClaim
  seniorHistory : Bool := false
  adoptionCosts : List Nat := []
  businessA : Nat := 0
  businessB : Nat := 0
  priorAMT : Nat := 0
  otherB : Nat := 0
  otherState : List OtherState := []
  pte : Nat := 0
  unusedSolarAgainstAMT : Nat := 0
  otherRefundable : Nat := 0
  deriving FromJson, ToJson, Repr

structure CreditUse where
  aboveTMT : Int
  belowTMT : Int
  otherState : Int
  pte : Int
  left : Int
  deriving ToJson, Repr

-- RTC 17039 17039.4 17052.10 17063
def creditsUsed (c : Claims) (care ordinary afterExemptions tmt sourceAGI : Int) : CreditUse :=
  let a1 := aboveMinimum afterExemptions tmt care
  let businessA := aboveMinimum (afterExemptions-a1) tmt (min c.businessA 5000000)
  let prior := aboveMinimum (afterExemptions-a1-businessA) tmt c.priorAMT
  let above := a1 + businessA + prior
  let businessB := min (5000000-businessA) (c.businessB : Int)
  let below := min (afterExemptions-above) (businessB + ordinary + c.otherB)
  let stateBase := afterExemptions - above - below
  let other := min stateBase ((c.otherState.map (fun o => otherStateCredit o stateBase sourceAGI)).sum)
  let pteUsed := min (stateBase-other) (c.pte : Int)
  ⟨above, below, other, pteUsed, stateBase-other-pteUsed⟩

theorem credits_balance (c : Claims) (care ordinary regular tmt sourceAGI : Int) :
    let u := creditsUsed c care ordinary regular tmt sourceAGI
    u.aboveTMT + u.belowTMT + u.otherState + u.pte + u.left = regular := by
  dsimp only [creditsUsed]; omega

end California
