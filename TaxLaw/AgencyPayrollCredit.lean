import TaxLaw.EmployerAtThisSite
namespace TaxLaw.DefinitionLaw
open Lean
inductive WageCredit where
 | s41 | s45A | s45B | s45C | s45R | s45AA | s51 | s1396
 | s45S | comparableDisasterRetention | specifiedBySecretary | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure Remittance where
  contract : ServiceContract
  effective : Status
  enteredDuringSuspension : Bool
  currentServiceAndTerm : Bool
  reportedToIRS : Bool
  relatedUnder267bOr707bSubstituting10For50 : Bool
  remittedToSelfEmployedInThatCapacity : Bool
  quarter : CalendarQuarter
  credit : WageCredit
  agencyPaymentsWageTax : Nat × Nat
  customerPaidForThoseWagesAndTaxes : Nat × Nat
  deriving Repr,ToJson,FromJson
inductive EmployerRole where
 | outside3511
 | agencyLiableOtherEmployerNotExcluded
 | onlyAgencyEntrySuccessorExitPredecessor
 deriving Repr,DecidableEq,ToJson
structure PayrollRule where
  onRemittanceOnly : EmployerRole
  remittedWagesApplyingOrdinaryEmployerType : Nat
  creditGoesToCustomerAndAgencyMustFurnishInformation : Bool
  creditWagesAndEmploymentTaxes : Nat × Nat
  deriving Repr,DecidableEq,ToJson
def coveredPay (x : Remittance) :=
  usable x.contract && holdsFor x.effective x.enteredDuringSuspension && x.currentServiceAndTerm &&
   x.reportedToIRS && !x.relatedUnder267bOr707bSubstituting10For50 && !x.remittedToSelfEmployedInThatCapacity
def CoveredPay (x : Remittance) :=
  usable x.contract ∧ holdsFor x.effective x.enteredDuringSuspension ∧ x.currentServiceAndTerm ∧ x.reportedToIRS ∧
   ¬x.relatedUnder267bOr707bSubstituting10For50 ∧ ¬x.remittedToSelfEmployedInThatCapacity
def eligibleWages (x : Remittance) :=
 let (w,t):=x.agencyPaymentsWageTax
 let (c,a):=x.customerPaidForThoseWagesAndTaxes
 (min w c,min t a)
def employerFor (x : Remittance) : Option PayrollRule :=
 if !coveredPay x then some ⟨.outside3511,0,false,(0,0)⟩ else
 (atLeast85 x.quarter).map (fun hit =>
     let yes:= hit && x.credit != .other
     ⟨if hit then .onlyAgencyEntrySuccessorExitPredecessor else .agencyLiableOtherEmployerNotExcluded,
       x.agencyPaymentsWageTax.1,yes,if yes then eligibleWages x else (0,0)⟩)
/-- The credit rule assigns potentially eligible amounts. Eligibility
    under the substantive credit and actual payroll tax still need separate checks. -/
def Attribution (x : Remittance) (v : PayrollRule) :=
  (¬CoveredPay x ∧ v=⟨.outside3511,0,false,(0,0)⟩) ∨
  (CoveredPay x ∧ (atLeast85 x.quarter).isSome ∧
   (Hit x.quarter → v.onRemittanceOnly=.onlyAgencyEntrySuccessorExitPredecessor) ∧
   (¬Hit x.quarter → v.onRemittanceOnly=.agencyLiableOtherEmployerNotExcluded) ∧
   v.remittedWagesApplyingOrdinaryEmployerType=x.agencyPaymentsWageTax.1 ∧
   (v.creditGoesToCustomerAndAgencyMustFurnishInformation=true ↔ Hit x.quarter ∧ x.credit≠.other) ∧
   v.creditWagesAndEmploymentTaxes=(if v.creditGoesToCustomerAndAgencyMustFurnishInformation
       then eligibleWages x else (0,0)))
theorem exclusions_before_percentage (x : Remittance) (v : PayrollRule) :
 employerFor x=some v ↔ Attribution x v := by
 have applies : coveredPay x=true ↔ CoveredPay x := by simp [coveredPay,CoveredPay,and_assoc]
 unfold employerFor Attribution
 rw [←applies]
 cases h:coveredPay x
 · simp; exact eq_comm
 · cases t:atLeast85 x.quarter
   · simp
   · have eq:= ((any_time_that_quarter _ _).mp t).2.2.2.2
     rw [←eq]
     cases v; simp;grind

def forThisEmployer (n : Nat) : Remittance :=
 ⟨appliesAtWork,.active,false,true,true,false,false,twoDates n,.s41,(10000,760),(9000,700)⟩
end TaxLaw.DefinitionLaw
