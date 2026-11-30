import TaxLaw.CompanyBusinessTests
import TaxLaw.PropertyExpensedAndCarried

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Machine (First Year Split additional ceiling)

structure ExpensingCA where
  first : First
  annual : Year
  section179 : Bool
  timelyPrescribedElection : Bool := true
  requestedRevocation : Bool := false
  ftbConsent : Bool := false
  firstEligibleTaxYear : Bool := true
  disallowed24427SpouseAncestorDescendantRule : Bool := false
  affiliatedChainOtherwise1504 : Bool := false
  minimumVoteBP : Nat := 0
  minimumValueBP : Nat := 0
  acquiredWithinGroup : Bool := false
  carriesTransferorBasis : Bool := false
  ftbShare179 : Nat := 25000
  ftbShareFirstBasis : Nat := 10000
  deriving Repr, FromJson, ToJson

def electionGroup (x : ExpensingCA) :=
  x.affiliatedChainOtherwise1504 && x.minimumVoteBP > 5000 && x.minimumValueBP > 5000

def expensePurchase (x : ExpensingCA) :=
  !x.carriesTransferorBasis && !x.disallowed24427SpouseAncestorDescendantRule &&
    !(electionGroup x && x.acquiredWithinGroup)

def firstPortion (x : ExpensingCA) : First :=
  { x.first with
    tangiblePersonalDepreciablePurchasedForTrade := x.first.tangiblePersonalDepreciablePurchasedForTrade &&
      expensePurchase x && x.firstEligibleTaxYear
    selectedBasisExcludingSubstitutedCost := min x.first.selectedBasisExcludingSubstitutedCost
      (if electionGroup x then x.ftbShareFirstBasis else 10000)
    othersInGroupSelected := if electionGroup x then x.first.othersInGroupSelected else 0 }

def stateElectionValid (x : ExpensingCA) :=
  x.timelyPrescribedElection && !(x.requestedRevocation && x.ftbConsent)

/-- Annual qualifying purchases are the entire group's cost. Income,
    apportioned ceiling, prior carry and elected costs are this member's. -/
def electionSplitCA (x : ExpensingCA) : Option Split := do
  if !x.section179 || !stateElectionValid x then return ← none
  let member := if electionGroup x then x.ftbShare179 else 25000
  let y := x.annual
  if y.newElection > member then return ← none
  ExpenseLaw.byExpense true {y with activeIncomeExcluding179 := min member y.activeIncomeExcluding179}

def expensingRows (x : ExpensingCA) : List Finding :=
  let ins := instructionIf
  let purchased := expensePurchase x
  let group := electionGroup x
  let a := firstPortion x
  let valid := stateElectionValid x
  let decision := electionSplitCA x
  let taking179 := decision.isSome
  let s := decision.getD ⟨0,0,0,0⟩
  [amountIf (valid && !x.section179) (additional a),
   amountIf (valid && !x.section179) (min a.selectedBasisExcludingSubstitutedCost (10000-a.othersInGroupSelected)),
   amountIf taking179 (s.current+s.prior) ++ reviewIf (valid && x.section179 && decision.isNone) "Verify group-wide qualifying purchases, ceilings and allocated current election.",
   amountIf x.section179 25000,
   amountIf x.section179 (ceiling true x.annual.qualifyingPurchases),
   amountIf taking179 (s.carryFromCurrent+s.carryFromPrior) ++ ins x.section179 "Prior disallowances use California law as of each service date.",
   ins x.section179 "Replace §179(c)(2) with the state election rule.",
   ins x.section179 "Exclude §179(d)(1)(A)(ii) software.",
   ins x.section179 "Exclude §179(e) disaster property rules.",
   ins x.timelyPrescribedElection "Election made as prescribed by the extended deadline.",
   ins (x.requestedRevocation && !x.ftbConsent) "Election remains binding.",
   ins (a.tangiblePersonalDepreciablePurchasedForTrade && a.acquired≥19590101 && a.life≥6) "Section 24356 property.",
   ins x.first.tangiblePersonalDepreciablePurchasedForTrade "Tangible business property depreciable under §§24349–24354.",
   ins (purchased && x.first.acquired>19581231) "Purchase after 1958.",
   ins (a.life≥6) "At acquisition, useful life of at least six years.",
   ins purchased "Acquisition satisfies §24356(d)(2).",
   ins x.disallowed24427SpouseAncestorDescendantRule "Exclude a §24427 purchase. Family is restricted to spouse, ancestors and lineal descendants.",
   ins (group && x.acquiredWithinGroup) "Exclude intra-group purchase.",
   ins x.carriesTransferorBasis "Exclude property with any transferor basis.",
   amountIf true a.selectedBasisExcludingSubstitutedCost,
   ins group "Aggregation covers both elections.",
   ins group "Treat the modified §1504 group as one taxpayer.",
   amountIf (group && x.section179) x.ftbShare179 ++ amountIf (group && !x.section179) x.ftbShareFirstBasis,
   ins group "Section 1504(a) with strictly over 50% substituted for at least 80%.",
   amountIf (valid && !x.section179) (additional a) ++ amountIf taking179 x.annual.newElection ++ ins valid "Adjust basis under §24916(b)(1) before other depreciation.",
   ins true "FTB prescribes implementation regulations."]

def nonconform179Rows (q : Machine.Object × Nat) : List Finding :=
  [instructionIf true "Exclude PL 114-113 §124. Property eligibility under state law." ++
     amountIf true (ExpenseLaw.property179 true q),
   instructionIf true "Exclude TCJA §13101. Federal 2025 comparison." ++
     amountIf true (ExpenseLaw.property179 false q)]

def single179CA : ExpensingCA :=
  { first := ⟨true,20250414,6,8000,6000⟩, annual := ⟨205000,12000,9000,24000⟩,
    section179 := true, affiliatedChainOtherwise1504 := true,
    minimumValueBP := 7000, minimumVoteBP := 6000, ftbShare179 := 16000 }
def firstGroupCA : ExpensingCA := {single179CA with section179 := false}

theorem election_method_and_voting_cutoff :
    electionSplitCA single179CA = some ⟨12000,4000,0,5000⟩ ∧
    electionSplitCA firstGroupCA = none ∧
    additional (firstPortion firstGroupCA) = 800 ∧
    additional (firstPortion {firstGroupCA with minimumVoteBP := 5000}) = 1600 ∧
    ceiling true 225000 = 0 ∧ ceiling false 225000 = 2500000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
