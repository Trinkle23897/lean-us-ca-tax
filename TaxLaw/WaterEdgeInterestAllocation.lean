import TaxLaw.DividendDeductionScreens
import TaxLaw.DividendCalifornia
import TaxLaw.FranchiseInterest
import TaxLaw.InterestInstruments

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- FTB 2424 (2025), lines 15–17. Limit assignable interest to the
-- deduction on line 1 before multiplying by the applicable percentage.
-- Compute foreign construction and other foreign investments separately.
def projectDeduction (e : DRD.Edge) :=
  if DRD.qualifies e && DRD.buildingProject e.work then
    min (e.grossReceived-e.otherDeductionOr25106) e.remainingFromProject else 0
def offset2424 (e : DRD.Edge) (general project : Nat) :=
  let total := DRD.edge e
  let full := min total (projectDeduction e)
  let applied := Interest.foreignOffset 2025 (min general (total-full)) 7500
  min total (applied + min project full)
set_option maxRecDepth 50000 in
theorem apply_cap_first (e : DRD.Edge) (g p : Nat) :
    offset2424 e g p ≤ DRD.edge e ∧ offset2424 e g p ≤ g+p := by
  let full := min (DRD.edge e) (projectDeduction e)
  let used := min g (DRD.edge e-full)
  change min (DRD.edge e) ((used*7500+5000)/10000 + min p full) ≤ DRD.edge e ∧
    min (DRD.edge e) ((used*7500+5000)/10000 + min p full) ≤ g+p
  have h : used ≤ g := Nat.min_le_left _ _
  omega

structure ForeignInvestment where
  totalInterest : Nat := 0
  specificallyForeign : Nat := 0
  specificallyDomestic : Nat := 0
  unassignedBefore1988 : Nat := 0
  restrictedProceedsFrom1988 : Nat := 0
  unassignedForeignInvestment : Nat := 0
  unassignedAssets : Nat := 0
  deriving Repr, FromJson, ToJson
def allocableExpense (x : ForeignInvestment) :=
  x.totalInterest-x.specificallyForeign-x.specificallyDomestic-x.restrictedProceedsFrom1988
def foreignAssigned (x : ForeignInvestment) :=
  x.specificallyForeign+DRD.ratio x.unassignedForeignInvestment x.unassignedAssets (allocableExpense x)
def validInvestment (x : ForeignInvestment) :=
  x.specificallyForeign+x.specificallyDomestic+x.unassignedBefore1988+x.restrictedProceedsFrom1988 ≤ x.totalInterest &&
  x.unassignedForeignInvestment ≤ x.unassignedAssets &&
  (allocableExpense x == 0 || x.unassignedAssets > 0)

structure EdgeInterest where
  facts : DRD.Edge
  verified25110GroupFactorsAndAllocations : Bool
  book : BondLaw.Offset
  general : ForeignInvestment
  project : ForeignInvestment
  relatedInterestDate : California.Date
  payableOnDemand : Bool
  alsoOutstandingOn : California.Date
  deriving Repr, FromJson, ToJson
def validEdgeBook (x : EdgeInterest) :=
  x.verified25110GroupFactorsAndAllocations && DRD.validEdge x.facts
def validInterestBook (x : EdgeInterest) :=
  validEdgeBook x && x.relatedInterestDate.valid && x.alsoOutstandingOn.valid &&
    x.book.amountCoveredBy24402or24411 ≤ x.book.nonformulaDividends &&
    x.book.amountCoveredBy24402or24411 ≤ DRD.edge x.facts &&
    (!x.facts.waterEdgeReport || x.book.apportionedUnder25101or25110) &&
    (DRD.edge x.facts == 0 || (validInvestment x.general && validInvestment x.project &&
      x.general.totalInterest+x.project.totalInterest == x.book.expenseAllowableBefore163j))
def cappedOffset (x : EdgeInterest) :=
  offset2424 x.facts (foreignAssigned x.general) (foreignAssigned x.project)
def afterForeignOffset (x : EdgeInterest) :=
  {x.book with expenseAllowableBefore163j := x.book.expenseAllowableBefore163j-cappedOffset x}
theorem offset_then_allocate (x : EdgeInterest) (v : Nat × Nat)
    (ok : cappedOffset x ≤ x.book.expenseAllowableBefore163j)
    (allocated : BondLaw.offsets (afterForeignOffset x) = some v) :
    v.1 + v.2 + cappedOffset x = x.book.expenseAllowableBefore163j := by
  have h := ((BondLaw.apply_to_nonformula _ _).mp allocated).1
  simp only [afterForeignOffset] at h
  omega

def edgeInvestment : EdgeInterest :=
  let e : DRD.Edge := ⟨true,2000,2000,1999,5001,10000,1000,1000,⟨true,51,100,false,true⟩⟩
  ⟨e,true,⟨10000,true,1000,500,1000,500⟩,⟨8000,4000,0,100,0,3,4⟩,⟨2000,1500,500,0,0,0,0⟩,
   ⟨2025,11,20⟩,false,⟨2025,11,20⟩⟩
theorem construction_and_general_caps :
    let x := edgeInvestment
    validInterestBook x ∧ DRD.edge x.facts = 7000 ∧
    foreignAssigned x.general = 7000 ∧ cappedOffset x = 5500 ∧
    BondLaw.offsets (afterForeignOffset x) = some (3500,1000) ∧
    cappedOffset {x with facts := {x.facts with usSalesBP := 2000}} = 0 ∧
    projectDeduction {x.facts with work := {x.facts.work with costForRealAlteration := 50}} = 0 :=
  by decide +kernel

def interestRows (x : EdgeInterest) : List Finding :=
  let ok := validInterestBook x
  let f := ok && DRD.qualifies x.facts
  let apportioned := ok && x.book.apportionedUnder25101or25110
  let v := (BondLaw.offsets (afterForeignOffset x)).getD (0,0)
  let historic := BondLaw.timing7210 (x.relatedInterestDate.stamp,x.payableOnDemand,x.alsoOutstandingOn.stamp)
  [[clause ok False (.dollars x.book.expenseAllowableBefore163j),
    clause (¬ok) False (.review "Verify deductible expenses, Form 2424 assets, assignments and nonformula dividends.")],
   [clause ok False (.dollars v.1),clause apportioned False (.dollars v.2)],
   [clause f False (.dollars (foreignAssigned x.general)),clause f False (.dollars (foreignAssigned x.project))],
   amountIf ok (cappedOffset x),
   instructionIf (ok && historic) "Apply the effective date in P.L. 101-239 §7210(b).",
   instructionIf ok "Determine California expense without the federal §163(j) limitation."]
def dividendEdgeRows (x : EdgeInterest) : List Finding :=
  let e := x.facts
  let ok := validEdgeBook x
  let water := ok && e.waterEdgeReport
  let p := e.work
  let construction := water && e.remainingFromProject > 0
  [[clause water (¬DRD.qualifies e) (.dollars (DRD.edge e)),
    clause water False (.dollars (e.grossReceived-e.otherDeductionOr25106)),
    clause (¬ok) False (.review "Verify §25110 group membership, all three factors, voting power, prior eliminations and project costs.")],
   instructionIf (water && e.usSalesBP+e.usPropertyBP+e.usPayrollBP < 6000) "U.S. factor average below one fifth.",
   instructionIf (water && e.voteOfGroupBP > 5000) "Group holds a majority of direct and indirect voting power.",
   instructionIf water "Include corporations whose income and factors enter the §25110 computation.",
   amountIf water (projectDeduction e), amountIf construction e.remainingFromProject,
   instructionIf (construction && DRD.buildingProject p) "Qualifying construction at a site outside taxpayer control.",
   instructionIf (construction && p.unrelatedCommission) "Project for an unaffiliated customer, including government.",
   instructionIf (construction && 2*p.costForRealAlteration > p.totalPerformanceCost) "A majority of costs concerns real-property additions, improvements or alterations.",
   instructionIf (construction && p.operationsRentLeaseOrDepletion) "Exclude operation, rental, leasing and depletion.",
   instructionIf (construction && p.siteDeterminedByNatureNotContract) "The project itself determines where most construction occurs."]

inductive WaterQuestion where
  | offsets24344 (x : EdgeInterest)
  | receipts24411 (x : EdgeInterest)
  deriving Repr, FromJson, ToJson
def waterPlan : WaterQuestion → Plan Effect
  | .offsets24344 x => ⟨"24344",interestRows x⟩
  | .receipts24411 x => ⟨"24411",dividendEdgeRows x⟩
abbrev waterInvestmentRule := readPlan waterPlan
theorem waterInvestment_cases (k : String) (q : WaterQuestion) (v : Judgments Effect) :
    resolve (waterInvestmentRule k) q = some v ↔ permits (waterInvestmentRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
