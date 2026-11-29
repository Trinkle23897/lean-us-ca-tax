import TaxLaw.HoldingGroupIncome
namespace TaxLaw.BarrierLaw
open Lean
-- Tax Reform Act 1986 §502 as amended, note to IRC §469,
-- adopted by RTC 17561(e), 24692(f). Calendar years. Only cash
-- or other property. Treat a binding contract as holding. The
-- date of the FIRST building controls; annual tests include
-- operator certification and the four specified §1250 clauses.
open California (Date)
structure OldProject where
 writtenBindingContract : Date
 firstService : Date
 testsAndCertificatesCurrent : Bool
 continuousPartnershipWithoutTermination : Bool
 assisted515 : Bool
 townPopulation : Nat
 outsideMetro : Bool
 paymentsRemaining1986 : Nat
 paymentsRequired : Nat
 deriving Repr,FromJson,ToJson
def isRural (x : OldProject) :=
 x.assisted515 && x.townPopulation<10000 && x.outsideMetro &&
 2*x.paymentsRemaining1986≥x.paymentsRequired
def mustHoldOn (x : OldProject) :=
 if x.firstService.stamp>19860816 then 19861231
 else if x.firstService.stamp≥19851231 && x.continuousPartnershipWithoutTermination
      then 19881231 else 19860816
def reliefYears (x : OldProject) : Nat × Nat × Nat :=
 (mustHoldOn x,if isRural x then (35,5) else (50,6))
theorem special_projects (x : OldProject) (v : Nat × Nat × Nat) :
 some (reliefYears x)=some v ↔
 (v.1=(if 19851231≤x.firstService.stamp ∧ x.firstService.stamp≤19860816 ∧
  x.continuousPartnershipWithoutTermination then 19881231
  else if x.firstService.stamp≤19860816 then 19860816 else 19861231)) ∧
 (v.2=(if x.assisted515 ∧ x.outsideMetro ∧ x.townPopulation<10000 ∧
   x.paymentsRequired≤2*x.paymentsRemaining1986 then (35,5) else (50,6))) := by
 cases v;simp [reliefYears,mustHoldOn,isRural];grind
structure OldInvestor where
 building : OldProject
 naturalPersonHeldOrContractOn : List Nat
 initialInvestment : Nat
 lastObligationYear : Nat
 firstIneligibleYear : Option Nat
 estateYearAfterDeath : Option Nat
 dueAfter1986 : Nat
 totalObligation : Nat
 lossYear : Nat
 loss : Nat
 benefitAllowedToAnyoneAtProject : Option Bool
 historyConfirmed : Bool
 deriving Repr,FromJson,ToJson
def history502 (x : OldInvestor) :=
 let b:=x.building
 x.historyConfirmed && b.writtenBindingContract.valid && b.firstService.valid &&
 0<b.paymentsRequired && b.paymentsRemaining1986≤b.paymentsRequired &&
 0<x.totalObligation && x.dueAfter1986≤x.totalObligation &&
 x.lastObligationYear≥x.initialInvestment && x.estateYearAfterDeath.all (·>0)
def withinRelief (x : OldInvestor) :=
 let b:=x.building
 let years:=reliefYears b
 b.writtenBindingContract.stamp≤19860816 && b.firstService.year<1989 &&
 b.testsAndCertificatesCurrent && x.naturalPersonHeldOrContractOn.contains years.1 &&
 x.initialInvestment≥1984 && 100*x.dueAfter1986≥years.2.1*x.totalObligation &&
 x.lossYear≥x.initialInvestment && x.lastObligationYear+1≥x.lossYear &&
 x.initialInvestment+years.2.2≥x.lossYear &&
 x.firstIneligibleYear.all (x.lossYear<·) && x.estateYearAfterDeath.all (·≤2)
-- Eligibility of the requested loss is separate from whether
-- ANY person has already been allowed the benefit. Do not award
-- the federal credit from the absence of this particular bar.
def oldHousing (x : OldInvestor) :=
 if history502 x then x.benefitAllowedToAnyoneAtProject.map
  (fun used=>(if withinRelief x then x.loss else 0,used)) else none
theorem bar_follows_project (x : OldInvestor) (v : Nat × Bool) :
 oldHousing x=some v ↔ history502 x ∧ x.benefitAllowedToAnyoneAtProject=some v.2 ∧
  (withinRelief x → v.1=x.loss) ∧ (¬withinRelief x → v.1=0) := by
 cases v;cases k:withinRelief x <;>simp [oldHousing,k] <;>grind
theorem after_relief (x : OldInvestor) (used : Bool) (h : history502 x)
 (q : x.benefitAllowedToAnyoneAtProject=some used) (y : x.initialInvestment+6<x.lossYear) :
 oldHousing x=some (0,used) := by
 apply (bar_follows_project ..).mpr
 refine ⟨h,q,?_,fun _=>rfl⟩
 unfold withinRelief
 cases p:isRural x.building <;>simp [reliefYears,p] <;>grind
def farmProject (y : Nat) : OldInvestor :=
 let site:OldProject:=⟨⟨1986,1,2⟩,⟨1986,8,16⟩,true,true,true,9999,true,3,6⟩
 ⟨site,[19881231],1986,1991,none,none,35000,100000,y,24000,some true,true⟩
end TaxLaw.BarrierLaw
