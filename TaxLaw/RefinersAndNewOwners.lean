import TaxLaw.NewBasisInFamily
import TaxLaw.EmployeeOwnership
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (WorkerCooperative Reinvestment EmployeeSale Jurisdiction)
deriving instance Repr,FromJson,ToJson for WorkerCooperative,Reinvestment,EmployeeSale

structure WorkerShares where
 partIOfT : Bool
 employeesAmongMembers : Markets.Fraction
 memberVotingStock : Markets.Fraction
 directorsChosenBySingleVoteMembers : Markets.Fraction
 combinedEarningsAndLossesByPatronageOrCapital : Markets.Fraction
 deriving Repr,ToJson,FromJson
def entries (w : WorkerShares) :=
 [w.employeesAmongMembers,w.memberVotingStock,w.directorsChosenBySingleVoteMembers,w.combinedEarningsAndLossesByPatronageOrCapital]
def cooperative (x : WorkerShares) :=
 if (entries x).all Markets.Fraction.valid then
    some (Disposition.workerOwned ⟨x.partIOfT,x.employeesAmongMembers.majority,
      x.memberVotingStock.majority,x.directorsChosenBySingleVoteMembers.majority,
      x.combinedEarningsAndLossesByPatronageOrCapital.majority⟩) else none
theorem each_majority (q : WorkerShares) (v : Bool) :
 cooperative q=some v ↔ (∀ f∈entries q,f.valid) ∧
 (v=true ↔ q.partIOfT ∧ ∀ f∈entries q,2*f.owned>f.total) := by
 cases v <;>simp [cooperative,entries,Disposition.workerOwned,Markets.Fraction.majority] <;>grind

def reliable (p : EmployeeSale) :=
 p.transferred.valid2025 && p.minClassPPM≤1000000 && p.valuePPM≤1000000 &&
  p.productsFromCoopOrFarmersPriorYearPPM≤1000000 && p.longGain≤p.proceeds
def matchesBuyer (j : Jurisdiction) (p : EmployeeSale) :=
 if j=.federal ∧ p.domesticRefinerOrProcessorFarmerMarketingCoop ∧ p.productsFromCoopOrFarmersPriorYearPPM>500000 then
    p.minClassPPM=1000000 ∨ p.valuePPM=1000000
 else
    p.employer409lPrivateC ∧ ¬p.inCGross ∧
    (p.plan4975 ∨ p.worker.any Disposition.workerOwned) ∧
    (p.minClassPPM≥300000 ∨ p.valuePPM≥300000)
def Conditions (j : Jurisdiction) (p : EmployeeSale) :=
 ¬p.ordinarySaleByUnderwriter ∧ p.issuerDomestic ∧ ¬p.planDistributionOrEmployeeOptionShares ∧
 p.heldAtLeastThreeYears ∧ p.timelyElectionWithExtensionAndConsent4978and4979A ∧ matchesBuyer j p
def eligible (j : Jurisdiction) (p : EmployeeSale) :=
 if reliable p then some (Disposition.esop j p) else none
theorem ownership_as_of_sale (j : Jurisdiction) (p : EmployeeSale) (v : Bool) :
 eligible j p=some v ↔ reliable p ∧ (v=true ↔ Conditions j p) := by
 have t:reliable p → (Disposition.esop j p ↔ Conditions j p):=by
   simp [Conditions,matchesBuyer,reliable,Disposition.esop,Disposition.hasBuyer,Disposition.farmSale,
     Disposition.farmPath,Disposition.owns]
   grind
 cases v <;>simp [eligible] <;>grind
theorem both_remove_farm_exception (s : EmployeeSale) :
 Disposition.farmPath .companyCA s=false ∧
 Disposition.farmPath .individualCA s=false ∧ eligible .companyCA s=eligible .individualCA s := by
 have b : (Jurisdiction.companyCA==.federal)=false:=rfl
 have c : (Jurisdiction.individualCA==.federal)=false:=rfl
 simp [eligible,Disposition.esop,Disposition.hasBuyer,Disposition.farmPath,Disposition.farmSale,b,c]

def buyEmployee (day month cost : Nat) : Reinvestment :=
 ⟨⟨2025,month,day⟩,cost,true,true,false,500001,25000,100000,false⟩
def refiner (percent : Nat) : EmployeeSale :=
 ⟨⟨2025,5,10⟩,true,false,true,false,false,true,false,false,none,
   true,500001,percent,percent,260000,160000,
   [buyEmployee 10 2 70000,buyEmployee 7 7 180000]⟩
def toPlan : EmployeeSale :=
 {refiner 300000 with
     employer409lPrivateC:=true,plan4975:=true,
     domesticRefinerOrProcessorFarmerMarketingCoop:=false}
theorem corporate_override :
 let q:={refiner 1000000 with inCGross:=true}
 eligible .federal q=some true ∧ eligible .companyCA q=some false ∧ eligible .individualCA q=some false ∧
 eligible .federal {q with valuePPM:=999999,minClassPPM:=999999}=some false ∧
 eligible .federal {q with ordinarySaleByUnderwriter:=true}=some false := by decide +kernel
end TaxLaw.ExchangeGainLaw
