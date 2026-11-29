import TaxLaw.YearOfCharge
namespace TaxLaw.EnterpriseLaw
open Lean
def cents (s : California.Enterprise.Factor) : California.Enterprise.Factor :=
  ⟨100*s.here,100*s.total⟩
def own (x : Corp.Activities) : Row :=
    ⟨1,.direct,1,1,cents x.sales,cents x.property,cents x.payroll⟩
def stable (k : Kind) : Firm :=
   let a := {Cases.regularCA with qualifiedHere := false}
   let s : Corp.State := {activities := a, apportionment := .allHere,bankOrFinancial := classify k != .operating}
   ⟨{Cases.company with state := s},.continuing,k,[own a],true,true⟩
def formed (day : Nat) (dormant : Bool) : Firm :=
   let form := Registration.first2024 ⟨2024,12,day⟩ dormant
   let c := (stable ⟨.operating,false⟩).company
   let a := {c.state.activities with firstTaxableYearAfterSOS := (initial form).getD false}
   let u := {Cases.regularUS with group := ⟨2024,[⟨1,0,0,0⟩],false,none⟩,adjustedFinancialIncome := 5000}
   ⟨{c with operatingProfit := 5000,us := u,state := {c.state with activities := a}},
       form,⟨.operating,false⟩,[own a],true,true⟩
-- Stipulated 92k operating profit allocated elsewhere, 8k
-- separately allocated here. Do not infer Schedule R income
-- or partnership income from the amount of receipts.
def outsider (additionalCent : Nat) : Firm :=
   let a := {Cases.interstate.state.activities with sales := ⟨0,300000⟩}
   let c : Corp.Corporation2025 := {Cases.company with operatingProfit := 92000,nonbusinessHere := 8000,state := {activities := a,apportionment := .allElsewhere}}
   let part := Row.mk 2 .partnership 1 4 ⟨50000000+additionalCent,80000000⟩ ⟨0,4800000⟩ ⟨0,8400000⟩
   ⟨c,.neither,⟨.operating,false⟩,[own a,part],true,true⟩
def assessedAmounts (f : Firm) :=
  (corporation f).toOption.map fun r =>
    (r.attributed.doingUnder23101,r.tax.california.minimum,r.tax.california.tax,r.tax.federal.netTax,r.tax.netTax)
theorem tiny_interest :
   assessedAmounts (outsider 0) = some (false,0,707,20852,21559) ∧
   assessedAmounts (outsider 1) = some (true,800,800,20832,21632) := by decide +kernel
theorem registration_flows_through :
   assessedAmounts (formed 17 true) = some (true,0,442,957,1399) ∧
   assessedAmounts (formed 16 true) = some (true,800,800,882,1682) ∧
   assessedAmounts (formed 17 false) = some (true,800,800,882,1682) := by
   refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem subsidiary_of_bank :
   assessedAmounts (stable ⟨.financing,true⟩) = some (true,800,8840,19144,27984) ∧
   assessedAmounts (stable ⟨.financing,false⟩) = some (true,800,10840,18724,29564) ∧
   assessedAmounts (stable ⟨.bank,false⟩) = some (true,800,10840,18724,29564) := by
   refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.EnterpriseLaw
