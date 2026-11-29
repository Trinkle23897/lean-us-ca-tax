import TaxLaw.OwnerScenarios
namespace TaxLaw.OwnerBill
open Lean
open Quoted
set_option maxRecDepth 100000 in
set_option maxHeartbeats 7000000 in
theorem owner_comparisons :
    measure true false .receipts = some (27913,3958,1500,9300,42671) ∧
    measure false false .receipts = some (29699,13258,1500,0,44457) ∧
    measure true false .income = some (28285,3958,1500,9300,43043) ∧
    measure true true .receipts = some (30013,4772,1500,9300,45585) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.OwnerBill
