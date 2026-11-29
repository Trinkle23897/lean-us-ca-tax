import TaxLaw.AssessingStockAwards
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Departure ESOPSale continuingSecurity)

def CountedDisposition : Departure → Prop
  | .ordinary => True
  | .retire months => months < 714
  | _ => False

/-- Single acquisition within §4978. Price and worker FMV are
    dollars per share. Output disposition status, covered share
    count for this disposition, and cents payable by the signer. -/
def validDisposal (x : ESOPSale) :=
  x.verifiedOneLotEmployerSharesRequiredStatementAndCounts &&
    x.obtained.valid && x.sold.valid2025 && (ISO.afterMonths x.obtained 36).valid &&
    x.obtained.stamp < x.sold.stamp && x.valueHeldAfterBP ≤ 10000 &&
    x.postDispositionCount+x.sharesDisposed == x.otherBeforeDisposition+x.coveredWithinPeriod

def disposalTax (x : ESOPSale) : Option (Bool × Nat × Nat) :=
  if !validDisposal x then none
  else if continuingSecurity x.reason then some (false,0,0)
  else some (true,EmployeePlan.coveredOut x,10*EmployeePlan.involvedSale x)

def HasBothTests (x : ESOPSale) :=
  x.sold.stamp ≤ (ISO.afterMonths x.obtained 36).stamp ∧
   (x.postDispositionCount<x.postSaleTestCount ∨ x.valueHeldAfterBP<3000 ∨
       x.gratuitous664g ∧ x.valueHeldAfterBP<6000)

def QualifiedBlock (x : ESOPSale) (v : Bool × Nat × Nat) :=
 validDisposal x ∧
 ((continuingSecurity x.reason ∧ v=(false,0,0)) ∨
  (¬continuingSecurity x.reason ∧ v.1 ∧
   ((¬CountedDisposition x.reason ∧ v.2.1=x.sharesDisposed-x.otherBeforeDisposition ∧ v.2.2=0) ∨
    (CountedDisposition x.reason ∧ v.2.1=min x.coveredWithinPeriod x.sharesDisposed ∧
     (HasBothTests x →
       v.2.2=10*(v.2.1 * max x.dollarsEach (x.employeeDistributionFairValueEach.getD 0))) ∧
     (¬HasBothTests x → v.2.2=0)))))

theorem reversed_order_and_price_floor (x : ESOPSale) (v : Bool × Nat × Nat) :
    disposalTax x=some v ↔ QualifiedBlock x v := by
  have rev : CountedDisposition x.reason ↔ ¬EmployeePlan.reversal x.reason := by
    cases x.reason <;> simp [CountedDisposition,EmployeePlan.reversal]
  have threshold : HasBothTests x ↔
         x.sold.stamp ≤ (ISO.afterMonths x.obtained 36).stamp ∧ EmployeePlan.fallen x := by
    simp [HasBothTests,EmployeePlan.fallen];grind
  by_cases ok : validDisposal x
  · have order : x.obtained.stamp<x.sold.stamp ∧
                 x.sharesDisposed-x.otherBeforeDisposition≤x.coveredWithinPeriod := by
        unfold validDisposal at ok
        simp at ok
        omega
    obtain ⟨b,n,t⟩ := v
    cases h:EmployeePlan.reversal x.reason <;>
      simp [disposalTax,QualifiedBlock,ok,rev,h,EmployeePlan.involvedSale,
        EmployeePlan.coveredOut,threshold,Nat.not_le.mpr order.1] <;> grind
  · simp [disposalTax,QualifiedBlock,ok]
end TaxLaw.RetirementLaw
