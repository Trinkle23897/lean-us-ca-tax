import TaxLaw.CapitalChaptersOfState
import TaxLaw.FamilyInterest
namespace TaxLaw.AssetCharacterLaw
open Lean
structure Care where
 calendarYear : Nat
 loanYear : Nat
 outstandingBelowMarket : Bool
 attainedByLender : Nat
 attainedBySpouse : Option Nat
 writtenLifetimeRights : Bool
 independentWithSupport : Bool
 assistedOrNursingHousingAndCareAsNeededAndAvailable : Bool
 permittedServicesOnly : Bool
 designedForSuchContracts : Bool
 bothFacilities : Bool
 substantiallyAllIndependentResidentsCovered : Bool
 traditionalNursingHome : Bool
 yearEndStatusAndGuidanceVerified : Bool
 deriving Repr,ToJson,FromJson
def startYear (ca : Bool) := if ca then 2010 else 2006
def contract (q : Care) := q.writtenLifetimeRights && q.independentWithSupport &&
   q.assistedOrNursingHousingAndCareAsNeededAndAvailable && q.permittedServicesOnly
def facility (q : Care) := q.designedForSuchContracts && q.bothFacilities &&
   q.substantiallyAllIndependentResidentsCovered && !q.traditionalNursingHome
def continuing (ca : Bool) (q : Care) :=
 if !q.yearEndStatusAndGuidanceVerified || q.loanYear>q.calendarYear then none
 else
   let h:=decide (startYear ca≤q.calendarYear)
   some (h,h && q.outstandingBelowMarket && contract q && facility q &&
      (q.attainedByLender≥62 || q.attainedBySpouse.any (·≥62)))
theorem held_before_enactment (ca : Bool) (q : Care) (v : Bool × Bool) :
 continuing ca q=some v ↔
  q.yearEndStatusAndGuidanceVerified ∧ q.loanYear≤q.calendarYear ∧
  (v.1=true ↔ startYear ca≤q.calendarYear) ∧
  (v.2=true ↔ v.1 ∧ q.outstandingBelowMarket ∧ contract q ∧ facility q ∧
      (62≤q.attainedByLender ∨ ∃ n∈q.attainedBySpouse,62≤n)) := by
 rcases v with ⟨a,b⟩;cases g:q.attainedBySpouse <;>simp [continuing,g] <;>grind
def duplex (n : Nat) : Care :=
 ⟨2025,2001,true,60,some n,true,true,true,true,true,true,true,false,true⟩

open Examination (FamilyLoan)
def gift (x : FamilyLoan) :=
 if Examination.verified x then some (Examination.freeAmount x,Examination.incomeUnits x) else none
theorem imputed_interest (q : FamilyLoan) (v : Nat × Nat) :
 gift q=some v ↔ Examination.verified q ∧
 v.1=(if q.principal≤10000 ∧ ¬q.purchaseOrCarryIncomeProducingAssets then 0 else 422*q.principal) ∧
 v.2≤v.1 ∧
 (q.principal>100000→v.2=v.1) ∧
 (q.principal≤100000 →
   (q.borrower163dNetIncomeIncludingDeferredInterest≤1000→v.2=0) ∧
   (1000<q.borrower163dNetIncomeIncludingDeferredInterest →
     v.2=min v.1 (q.borrower163dNetIncomeIncludingDeferredInterest.toNat*10000))) := by
 cases v
 simp only [gift,Examination.incomeUnits,Examination.capacity,Examination.freeAmount,Examination.year2025BP,Examination.smallGift]
 grind

/-- Class of a single covered transaction. Non-gift term loans
    transfer the present-value deficit and add it to otherwise
    determined OID. A term gift uses the deficit for chapter 12. -/
structure Loan where
 gift : Bool
 demand : Bool
 principal : Nat
 pvRequired : Nat
 otherwiseOID : Nat
 periodForgone : Nat
 deriving Repr,FromJson,ToJson
def below (x : Loan) :=
 let gap:=x.principal-x.pvRequired
 let annual:=x.gift||x.demand
 (if annual then x.periodForgone else 0, if annual then 0 else gap,
  x.otherwiseOID+(if annual then 0 else gap), if x.gift && !x.demand then gap else 0)
theorem original_and_added (q : Loan) (v : Nat × Nat × Nat × Nat) :
 some (below q)=some v ↔
 (q.gift ∨ q.demand → v.1=q.periodForgone ∧ v.2.1=0) ∧
 (¬q.gift ∧ ¬q.demand → v.1=0 ∧ v.2.1=q.principal-q.pvRequired) ∧
 v.2.2.1=q.otherwiseOID+v.2.1 ∧
 v.2.2.2=(if q.gift ∧ ¬q.demand then q.principal-q.pvRequired else 0) := by
 rcases v with ⟨a,b,c,d⟩;cases h:q.gift <;>cases p:q.demand <;>simp [below,h,p] <;>omega
end TaxLaw.AssetCharacterLaw
