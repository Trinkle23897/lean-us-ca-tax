import TaxLaw.Title
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Title
open California (Date)
deriving instance Repr, ToJson, FromJson for Lease, Transaction, JointEvent, PlanAction
deriving instance Repr, ToJson for JointResult

inductive LeaseEvent where
  | created | terminated | lesseeSells | lessorSells
  deriving Repr, ToJson, FromJson, DecidableEq

structure Rental where
  taxableRealty : Bool
  action : LeaseEvent
  wholeMonthsWithOptions : Nat
  elapsedWholeMonths : Nat
  yearBeginning : Nat
  landWithEligibleHome : Bool
  manufacturedTaxedPart13 : Bool
  floatingTaxed229 : Bool
  independentExclusion : Bool
  deriving Repr, ToJson, FromJson

def effectiveLease (q : Rental) : Lease :=
  let original := q.action == .created || q.action == .terminated
  let length := q.wholeMonthsWithOptions - (if original then 0 else q.elapsedWholeMonths)
  let presumed := q.yearBeginning ≥ 1979 && q.landWithEligibleHome &&
    !q.manufacturedTaxedPart13 && !q.floatingTaxed229
  ⟨length, presumed, q.action == .lessorSells⟩

def saleSubjectToLease (q : Rental) : Resolution Extent :=
  let b := effectiveLease q
  ⟨q.taxableRealty, q.independentExclusion || (b.lessorTransfer && long b),
    .unlisted,Title.listed (.lease b),.excluded⟩

inductive InterestEvent where
  | transfer (facts : Transaction) (specificExclusion : Bool)
  | rental (facts : Rental)
  | saleCertificate (recordedUnderCCP729040a redemptionRightStillExists : Bool)
  | jointEvent (facts : JointEvent) (other62or63 : Bool)
  | benefits (event : PlanAction) (erisaDefinitions : Bool)
  | purchase (occurs consideration : Bool)
  deriving Repr, ToJson, FromJson

inductive TransferFinding where
  | extent (kind : Extent)
  | joint (interest : JointResult)
  | isPurchase (yes : Bool)
  deriving Repr, ToJson, DecidableEq

def exemptInterest (yes : Bool) : Resolution TransferFinding :=
  .onlyWhen yes (.extent .unlisted) (.extent .excluded)

def transferAnalysis : String → InterestEvent → Option (Resolution TransferFinding)
 | "61", .rental q => do
    guard (q.wholeMonthsWithOptions≥q.elapsedWholeMonths &&
          (q.action  !=  .created || q.elapsedWholeMonths==0))
    let r := saleSubjectToLease q
    return ⟨r.subject,r.exceptional,.extent r.elsewhere,.extent r.ordinarily,.extent r.overridden⟩
 | "61", .transfer x excluded => do
    if let .lease _ := x then none
    return ⟨true,excluded,.extent .unlisted,.extent (Title.listed x),.extent .excluded⟩
 | "62.11", .saleCertificate recorded current => some (exemptInterest (recorded && current))
 | "65", .jointEvent event other =>
    some ⟨true,other,.extent .unlisted,.joint (jointEffect event),.extent .excluded⟩
 | "66", .benefits event matchesDefinitions => do
    if let .acquireEmployerControlVotingBps before after := event then
      guard (before≤after && after≤10000)
    return exemptInterest (matchesDefinitions && erisa event)
 | "67", .purchase changed paid =>
    some (.onlyWhen (changed && paid) (.isPurchase false) (.isPurchase true))
 | _,_ => none

def leasedSeller (elapsed : Nat) (home : Bool) : InterestEvent :=
 .rental ⟨true,.lessorSells,480,elapsed,2025,home,false,false,false⟩

theorem lessor_35_years :
  resolve (transferAnalysis "61") (leasedSeller 60 false)=some (.extent .excluded) ∧
  resolve (transferAnalysis "61") (leasedSeller 61 false)=some (.extent .changedInterestOnly) ∧
  resolve (transferAnalysis "61") (leasedSeller 61 true)=some (.extent .excluded) := by decide +kernel

theorem purchase_test (change cost : Bool) :
  resolve (transferAnalysis "67") (.purchase change cost)=some (.isPurchase true) ↔
       change ∧ cost := by cases change <;> cases cost <;> decide +kernel

theorem kind_of_change (k : String) (x : InterestEvent) (v : TransferFinding) :
    resolve (transferAnalysis k) x=some v ↔ permits (transferAnalysis k) x v :=
  prescribed_effect (transferAnalysis k) x v
end TaxLaw.RealEstateLaw
