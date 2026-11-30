import TaxLaw.QualificationThroughCoverage
import TaxLaw.AnnuityBasis

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Pension

/-- Amounts in dollars. The quoted fixed period and receipts are monthly equivalents. -/
structure LifeOrTermPayment where
  terms : Contract
  consideration : Nat
  excludedBefore : Nat
  commencementSum : Nat
  excludedCommencementSum : Nat
  portionValue : Nat
  totalValue : Nat
  employeeRefundValue : Option Nat
  expectedByTreasuryTables : Nat
  ceasedUponDeath : Bool
  otherExcludedRefundOnDeath : Nat
  separateDCEmployeeAccount : Bool
  separateEmergencyAccount : Bool
  additionalStateBasis : Nat
  deriving Repr, ToJson, FromJson

def lifeContingent (x : Contract) :=
  match x.duration with
  | .fixed _ => false
  | _ => true

def periodicBasis (x : LifeOrTermPayment) :=
  let amount := x.consideration-x.excludedBefore-x.excludedCommencementSum
  if x.totalValue == x.portionValue then amount
  else (2*amount*x.portionValue + x.totalValue) / (2*x.totalValue)

def annuityTerms (x : LifeOrTermPayment) :=
  {x.terms with investmentAfterAnyPriorDistribution := periodicBasis x}

def expected72 (x : LifeOrTermPayment) :=
  match x.terms.duration with
  | .fixed n => n*x.terms.amountEachMonth
  | _ => x.expectedByTreasuryTables

def periodicExclusion72 (x : LifeOrTermPayment) : Option Nat := do
  let c := annuityTerms x
  guard (ReceiptsLaw.reached c && c.started.valid && c.started.year ≥ 1998 &&
    x.excludedCommencementSum ≤ x.commencementSum &&
    x.excludedBefore+x.excludedCommencementSum ≤ x.consideration &&
    x.portionValue > 0 && x.portionValue ≤ x.totalValue &&
    (x.portionValue == x.totalValue || lifeContingent c || c.guaranteedMonths ≥ 120))
  if simple c then return taxFree c
  let refund := if lifeContingent c then x.employeeRefundValue.getD 0 else 0
  guard (refund ≤ periodicBasis x)
  ratioExclusion (receipts c) (periodicBasis x-refund) (expected72 x) (unrecovered c)

def periodicPaymentRules (x : LifeOrTermPayment) : List Finding :=
  let c := annuityTerms x
  let cost := periodicBasis x
  let excluded := periodicExclusion72 x
  let remaining := excluded.map (unrecovered c - ·)
  let deduction := remaining.map (· - x.otherExcludedRefundOnDeath)
  let life := lifeContingent c
  let split := x.portionValue < x.totalValue && (life || c.guaranteedMonths ≥ 120)
  let death := x.ceasedUponDeath && remaining.getD 0 > 0
  let refund := x.employeeRefundValue.isSome
  let simpleMethod := simple c
  let general := !simpleMethod && excluded.isSome
  let adjust := general && life && refund
  let older := c.qualified4974c1To3 && c.ageAtStart ≥ 75 && c.guaranteedMonths ≥ 60
  let count := payments c.ageAtStart c.duration
  let lump := c.qualified4974c1To3 && x.commencementSum > 0
  [amountIf true (receipts c) ++ optionalAmount (excluded.map (receipts c - ·)),
   instructionIf split "Annuitize a distinct portion paid over life or for at least ten years.",
   instructionIf split "Determine the taxable amount as on a separate contract.",
   ratioIf split x.portionValue x.totalValue ++ amountIf split cost,
   dateIf split c.started,
   optionalAmount (if general then excluded else none),
   amountIf general (unrecovered c),
   instructionIf death "Allow a deduction for investment left when death ends payments.",
   instructionIf x.ceasedUponDeath "Payments ceased because the annuitant died after commencement.",
   optionalAmount (if death then remaining else none),
   optionalAmount (if death && !refund then deduction else none) ++ instructionIf (death && !refund) "Deduct on the annuitant's final return.",
   optionalAmount (if death && refund then deduction else none) ++ instructionIf (death && refund) "The refund recipient deducts in the year of receipt.",
   instructionIf death "Attribute the deduction to a business when applying section 172.",
   amountIf true (unrecovered c),
   amountIf true cost,
   amountIf true c.priorExclusions,
   amountIf true cost,
   amountIf true x.consideration,
   amountIf true (x.excludedBefore + x.excludedCommencementSum),
   instructionIf adjust "Subtract the contract's refund feature from investment in computing the exclusion ratio.",
   instructionIf life "Expected return depends on life.",
   instructionIf refund "Pay the estate or beneficiary after the annuitant's death.",
   instructionIf refund "Count employee consideration refunded, including a guaranteed minimum term.",
   amountIf adjust (x.employeeRefundValue.getD 0) ++ instructionIf adjust "Use the prescribed tables without discounting for interest. Omit employer-financed amounts.",
   amountIf general (expected72 x),
   amountIf (general && life) x.expectedByTreasuryTables,
   amountIf (general && !life) (expected72 x),
   dateIf true c.started,
   instructionIf simpleMethod "Apply the simplified method to this qualified employer annuity.",
   instructionIf simpleMethod "Displace the general exclusion ratio.",
   optionalAmount (if simpleMethod then excluded else none),
   shareIf simpleMethod cost count,
   amountIf simpleMethod cost,
   countIf simpleMethod count,
   optionalAmount (if simpleMethod then remaining else none) ++ instructionIf simpleMethod "Apply the cap on total recovery and death deduction.",
   countIf (simpleMethod && c.duration == .singleLife) count,
   countIf (simpleMethod && life && c.duration != .singleLife) count,
   instructionIf simpleMethod "Disregard the refund feature in computing investment.",
   instructionIf lump "Use the nonperiodic distribution rules for this commencement payment.",
   amountIf lump (x.commencementSum-x.excludedCommencementSum),
   amountIf lump x.excludedCommencementSum,
   instructionIf older "Use the general method at age 75 or above with at least sixty guaranteed months.",
   countIf simpleMethod c.monthsThisYear ++ reviewIf excluded.isNone "Verify annuity terms, commencement, historical method, investment, and the equivalent number of monthly payments.",
   instructionIf c.qualified4974c1To3 "Include the plans and contracts listed in section 4974(c)(1) through (3).",
   instructionIf x.separateDCEmployeeAccount "May separate employee contributions and allocable income under a defined contribution plan.",
   instructionIf x.separateEmergencyAccount "May separate 402A(e) emergency savings contributions and allocable income."]

def retirementAtSeventyFive (months : Nat) : LifeOrTermPayment :=
  ⟨⟨true,⟨2025,1,1⟩,75,.singleLife,months,0,0,12,1000⟩,
    36000,0,10000,4000,1,1,some 2000,120000,false,0,false,false,1200⟩

theorem five_year_guarantee_changes_cost_recovery :
    periodicExclusion72 (retirementAtSeventyFive 59) = some 2400 ∧
    periodicExclusion72 (retirementAtSeventyFive 60) = some 3000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
