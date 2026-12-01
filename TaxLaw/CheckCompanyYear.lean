import TaxLaw.CheckAlternatives
import TaxLaw.LimitsOnCharitableTransfers
import TaxLaw.PublicGrants
import TaxLaw.MethodChanges

namespace TaxLaw.CheckCompanyYear
open Lean StatutoryCheck
open California (Date)

structure Cash where
  paid : Date
  boardAuthorized : Option Date
  accrual : Bool
  electedAtFiling : Bool
  eligibleDonee24359 : Bool
  bankRecordOrWrittenDoneeRecord : Bool
  hasContemporaneousAcknowledgment : Bool
  federalAcknowledgmentRequirementsMet : Bool
  dollars : Nat
  deriving Repr, ToJson, FromJson

def substantiated (p : Cash) :=
  p.bankRecordOrWrittenDoneeRecord && (p.dollars < 250 ||
    p.hasContemporaneousAcknowledgment || p.federalAcknowledgmentRequirementsMet)

def timely (p : Cash) :=
  Charity.paid2025 p.paid.stamp p.accrual (p.boardAuthorized.any Date.valid2025) p.electedAtFiling

private def gap : Outcome Nat := .needs "Verify the payment date and authorization."

def contribution (p : Cash) : Outcome Nat :=
  if !p.paid.valid || !p.boardAuthorized.all Date.valid then gap
  else if !p.eligibleDonee24359 || !timely p then .outside
  else if !substantiated p then .special 0 else .ordinary p.dollars

def Payment (p : Cash) :=
  (20250101 ≤ p.paid.stamp ∧ p.paid.stamp ≤ 20251231) ∨
  (20260101 ≤ p.paid.stamp ∧ p.paid.stamp ≤ 20260415 ∧
    p.accrual ∧ p.electedAtFiling ∧ ∃ b, p.boardAuthorized = some b ∧ b.valid2025)

def Allow (p : Cash) (y : Outcome Nat) :=
  let valid := p.paid.valid ∧ p.boardAuthorized.all Date.valid
  let allowed := p.eligibleDonee24359 ∧ Payment p
  let proven := p.bankRecordOrWrittenDoneeRecord ∧
    (250 ≤ p.dollars → p.hasContemporaneousAcknowledgment ∨ p.federalAcknowledgmentRequirementsMet)
  (¬valid ∧ y = gap) ∨ (valid ∧ ((¬allowed ∧ y = .outside) ∨
    (allowed ∧ ((¬proven ∧ y = .special 0) ∨ (proven ∧ y = .ordinary p.dollars)))))

theorem board_and_filing (p : Cash) (y : Outcome Nat) :
    contribution p = y ↔ Allow p y := by
  have date : timely p ↔ Payment p := by
    cases h : p.boardAuthorized <;> simp [Payment,timely,Charity.paid2025,h] <;> grind
  simp only [Allow,←date]
  simp [contribution,substantiated]
  grind

def paid : Cash := ⟨⟨2026,4,15⟩,some ⟨2025,9,1⟩,true,true,true,true,false,true,250⟩
def gift := rule Allow contribution board_and_filing paid
theorem mid_april : contribution paid = .ordinary 250 ∧
    contribution {paid with federalAcknowledgmentRequirementsMet := false} = .special 0 ∧
    contribution {paid with paid := ⟨2026,4,16⟩} = .outside := by decide +kernel

open AnnualTaxLaw (CompanyLimit companyGift special_room_from_remaining_base nonpublicFarm)

structure Portion where
  totalThisYear : Nat
  excessBeforeNOLCoordination : Nat
  lastOrdinaryCarryYear : Nat
  deriving Repr, ToJson, DecidableEq

def limit (x : CompanyLimit) : Outcome Portion :=
  let n := (companyGift true x).1
  .ordinary ⟨n,x.ordinary+x.conservation-n,2030⟩

def Statute (x : CompanyLimit) (y : Outcome Portion) :=
  let total := x.ordinary+x.conservation
  ∃ allowed remainder, allowed = min total ((x.modifiedBase.toNat+5)/10) ∧
    allowed+remainder = total ∧ y = .ordinary ⟨allowed,remainder,2025+5⟩

theorem farmer_sunset (x : CompanyLimit) (y : Outcome Portion) : limit x = y ↔ Statute x y := by
  have k := (special_room_from_remaining_base true x (companyGift true x)).1 rfl
  simp [Charity.pct] at k
  simp [limit,Statute,k.1]
  grind

def farmer := rule Statute limit farmer_sunset nonpublicFarm

inductive Kind where
  | coveredPPP | secondDrawPPP | treasury1109 | eidl | targetedEidl | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq

structure Award where
  program : Kind
  exemptGrantOrAmountForgiven : Nat
  otherwiseDeductibleFundedCosts : Nat
  publiclyTraded : Bool
  validComparisons : List Aid.Receipts
  allComparisonEvidenceAvailable : Bool
  deriving Repr, ToJson, FromJson

inductive Expenses where
  | preserveAttributesBasisAndDeductions (allowable : Nat)
  | noPreservation
  | checkReceipts
  deriving Repr, ToJson, DecidableEq

structure Treatment where
  excludedIncome : Nat
  fundedExpenses : Expenses
  deriving Repr, ToJson, DecidableEq

def eligibleExpenses (a : Award) : Expenses :=
  let preserved := Expenses.preserveAttributesBasisAndDeductions a.otherwiseDeductibleFundedCosts
  if a.program == .eidl || a.program == .targetedEidl then preserved
  else if a.publiclyTraded then .noPreservation
  else if a.validComparisons.any Aid.down then preserved
  else if a.allComparisonEvidenceAvailable then .noPreservation else .checkReceipts

def award (a : Award) : Outcome Treatment :=
  if a.program == .unrelated then .outside
  else .ordinary ⟨a.exemptGrantOrAmountForgiven, eligibleExpenses a⟩

def Meets (a : Award) := ∃ p ∈ a.validComparisons,
  0 < p.earlier ∧ 4 * (p.earlier - p.later) ≥ p.earlier

def Relief (a : Award) (y : Outcome Treatment) :=
  let advance := a.program = .eidl ∨ a.program = .targetedEidl
  let keep := advance ∨ (¬a.publiclyTraded ∧ Meets a)
  let failed := ¬advance ∧ (a.publiclyTraded ∨ (a.allComparisonEvidenceAvailable ∧ ¬Meets a))
  (a.program = .unrelated ∧ y = .outside) ∨ (a.program ≠ .unrelated ∧
    ((keep ∧ y = .ordinary ⟨a.exemptGrantOrAmountForgiven,.preserveAttributesBasisAndDeductions a.otherwiseDeductibleFundedCosts⟩) ∨
     (failed ∧ y = .ordinary ⟨a.exemptGrantOrAmountForgiven,.noPreservation⟩) ∨
     (¬keep ∧ ¬failed ∧ y = .ordinary ⟨a.exemptGrantOrAmountForgiven,.checkReceipts⟩)))

theorem reduction (a : Award) (y : Outcome Treatment) : award a = y ↔ Relief a y := by
  have single (p : Aid.Receipts) : Aid.down p ↔
      0 < p.earlier ∧ 4 * (p.earlier-p.later) ≥ p.earlier := by
    simp [Aid.down]
    omega
  have all : a.validComparisons.any Aid.down ↔ Meets a := by
    simp [Meets,single]
  simp only [Relief,←all]
  simp [award,eligibleExpenses]
  grind

def quarter : Award := ⟨.coveredPPP,25000,12800,false,[⟨100000,75000⟩],true⟩
def loan := rule Relief award reduction quarter
theorem one_dollar :
    eligibleExpenses quarter = .preserveAttributesBasisAndDeductions 12800 ∧
    eligibleExpenses {quarter with validComparisons := [⟨100000,75001⟩]} = .noPreservation ∧
    eligibleExpenses {quarter with validComparisons := [],program := .eidl} =
      .preserveAttributesBasisAndDeductions 12800 := by decide +kernel

private def verify : Outcome Alt.Selected := .needs "Check the year, contract dates and class of construction costs."

def build (p : Alt.Contract) : Outcome Alt.Selected :=
  if Alt.validContract p then .ordinary (Accounts.inState p) else verify

def State (p : Alt.Contract) (v : Outcome Alt.Selected) :=
  let substantial (cost : Nat) := 80*p.estimatedTotal ≤ 100*cost
  let long := !p.completedInEntryYear
  let home := decide (substantial p.costAtMostFourUnitHomes)
  let residential := decide (substantial p.costAllResidential)
  let minimum := long && !home
  let short := p.estimatedMonths ≤ 24 && p.receipts448c
  let small := short && !p.prohibitedShelter
  let required := if minimum && !small then (if residential then 70 else 100) else 0
  (¬Alt.validContract p ∧ v = verify) ∨ (Alt.validContract p ∧
    v = .ordinary ⟨long,false,long && home,required,minimum,minimum && small,long && home && !short⟩)

theorem state_contract (p : Alt.Contract) (v : Outcome Alt.Selected) : build p = v ↔ State p v := by
  have eqn (a : Nat) : 80*p.estimatedTotal ≤ 100*a ↔ 4*p.estimatedTotal ≤ 5*a := by omega
  let short := p.estimatedMonths ≤ 24 && p.receipts448c
  have small : Alt.smallContract p = (short && !p.prohibitedShelter) := by
    simp [short,Alt.smallContract,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
  have large : (!p.receipts448c || p.estimatedMonths > 24) = !short := by
    cases h : p.receipts448c <;> by_cases m : p.estimatedMonths ≤ 24 <;> simp [short,h,m] <;> omega
  have schedule (t s : Bool) (n : Nat) :
      (if !t || s then 0 else n) = (if t && !s then n else 0) := by
    cases t <;> cases s <;> simp
  simp only [State,eqn,build,Accounts.inState,small,large,schedule,
    Alt.homeContract,Alt.residential,short]
  cases Alt.validContract p <;> simp <;> exact eq_comm

def construction := rule State build state_contract (Accounts.building true)
end TaxLaw.CheckCompanyYear
