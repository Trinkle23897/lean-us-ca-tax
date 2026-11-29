import TaxLaw.BankSales
namespace TaxLaw.DamageLaw
open Lean
open DebtCost
structure GivenDebt where
 entry : Debt
 bank582a : Bool
 section165lElectionOnLoss : Bool
 deductionByReserveMethod : Bool
 earlierClaimToPartAllowedInCA : Bool
 priorChargeIncludedInCurrentAmountCA : Nat
 deriving Repr,FromJson,ToJson
def revisedDebt (ca : Bool) (x : GivenDebt) : Debt :=
 let y:=x.entry
 let prior:=ca && y.stateFinancialUnder24348 && x.earlierClaimToPartAllowedInCA
 {y with security165g2C:=y.security165g2C && !x.bank582a,
         chargedOffThisYear:=y.chargedOffThisYear-(if prior then x.priorChargeIncludedInCurrentAmountCA else 0)}
def badLoan (ca : Bool) (x : GivenDebt) :=
 if x.section165lElectionOnLoss || x.deductionByReserveMethod then (Character.none,0)
 else loss ca (revisedDebt ca x)
def DebtTreatment (ca : Bool) (x : GivenDebt) (v : Character × Nat) : Prop :=
 let y:=revisedDebt ca x
 let partialLoss:=min y.chargedOffThisYear (min y.unrecoverableThisYear y.validDebtWithBasis)
 if partyBan y.political ∨ x.section165lElectionOnLoss ∨ x.deductionByReserveMethod then v=(.none,0)
 else if y.security165g2C then v=(.refer165g582,0)
 else if y.corporate ∨ y.businessWhenMadeAcquiredOrLost then
   if y.becameWhollyWorthless then
     v=(.ordinary,if ca && y.stateFinancialUnder24348 then min y.validDebtWithBasis y.chargedOffThisYear else y.validDebtWithBasis)
   else if partialLoss>0 then
     v=(if y.agentAllowsPartial then .ordinary else .agencyApprovalRequired,partialLoss)
   else v=(.none,0)
 else if y.becameWhollyWorthless then v=(.shortTermCapital,y.validDebtWithBasis) else v=(.none,0)
theorem debt_and_security (ca : Bool) (x : GivenDebt) (v : Character × Nat) :
 some (badLoan ca x)=some v ↔ DebtTreatment ca x v := by
 simp only [badLoan,loss,DebtTreatment,Option.some.injEq]
 generalize revisedDebt ca x=y
 have m:min y.validDebtWithBasis (min y.unrecoverableThisYear y.chargedOffThisYear)=
     min y.chargedOffThisYear (min y.unrecoverableThisYear y.validDebtWithBasis):=by omega
 simp only [m]
 generalize min y.chargedOffThisYear (min y.unrecoverableThisYear y.validDebtWithBasis)=n
 clear m
 simp;grind (splits:=13)
theorem charged_before (x : GivenDebt) (a : x.entry.stateFinancialUnder24348)
 (b : x.earlierClaimToPartAllowedInCA) (c : x.entry.corporate) :
 (badLoan true x).2≤x.entry.chargedOffThisYear-x.priorChargeIncludedInCurrentAmountCA := by
 have k: (revisedDebt true x).chargedOffThisYear=x.entry.chargedOffThisYear-x.priorChargeIncludedInCurrentAmountCA := by
   simp [revisedDebt,a,b]
 have p:(revisedDebt true x).stateFinancialUnder24348:=a
 have t:(revisedDebt true x).corporate:=c
 simp [badLoan,loss,p,t,k];grind
def bankNote (all : Bool) : GivenDebt :=
 let group:Political:=⟨false,true,false,0,0,false⟩
 ⟨⟨group,25000,true,true,true,true,all,8000,6000,true⟩,true,false,false,true,1000⟩
def friendNote (all : Bool) : GivenDebt :=
 ⟨⟨⟨false,false,false,0,0,false⟩,14000,false,false,false,false,all,9000,10000,true⟩,false,false,false,false,0⟩
theorem debts_differ :
 badLoan false (friendNote false)=(.none,0) ∧ badLoan false (friendNote true)=(.shortTermCapital,14000) ∧
 badLoan false (bankNote true)=(.ordinary,25000) ∧ badLoan true (bankNote true)=(.ordinary,5000) := by decide +kernel
end TaxLaw.DamageLaw
