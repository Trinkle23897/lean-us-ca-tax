import TaxLaw.PteYear
namespace TaxLaw.PteLedger
open Lean
open Quoted
open California (Date)
def periodCase (year month day : Nat) (fiscal : Bool) (paid : Nat) : Annual :=
  let last := if fiscal then Date.mk (year+1) 6 30 else ⟨year,12,31⟩
  let e := {StateOwner.exampleFTB paid with previousTax := 2000}
  ⟨⟨⟨year,month,day⟩,last⟩,true,true,fiscal,year ≥ 2026,true,none,true,true,true,e,800,false⟩

def key (spring : Bool) (old w : Nat) :=
  (file (owner spring old w)).toOption.map (fun r =>
    let a := r.afterCarry.income
    (a.federal.line.netTax,a.california.netTax,total Lot.available r.afterCarry.account.carry,
      r.personalAndEntityIncomeTaxes))

set_option maxRecDepth 160000 in
set_option maxHeartbeats 8000000 in
theorem year_end_comparisons :
    key false 0 100000 = some (27913,3958,0,42671) ∧
    key true 0 100000 = some (29219,3958,0,43977) ∧
    key false 2000 100000 = some (27913,1958,0,40671) ∧
    key false 2000 50000 = some (16062,0,2692,26862) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.PteLedger
