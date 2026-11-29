import TaxLaw.ServiceRating
namespace TaxLaw.Subclauses
open Lean
-- BOE-261-G uses the prior year and the ordinary income items,
-- not the special restoration of losses for postponement.
def priorIncome (h : Postponement.Household) :=
  Postponement.income .assistance false h
-- The downstream threshold is in whole dollars. Ceiling preserves
-- an inclusive comparison even when household income is in cents.
def thresholdDollars (v : Int) := (v.toNat+99)/100
theorem cents_over (v : Int) :
    thresholdDollars v ≤ 78718 ↔ v ≤ 7871800 := by unfold thresholdDollars;omega
theorem no_minor_addition (h : Postponement.Household) (r : Postponement.Resident)
    (minor : r.minor) : priorIncome {h with others:=r::h.others} = priorIncome h := by
  simp [priorIncome,Postponement.income,Postponement.householdMember,minor]

open California.Property
theorem prior_tier (a : Nat) (filed : Bool) (h : Postponement.Household) :
    exemptCents (.disabledVeteran (thresholdDollars (priorIncome h)) filed) a =
      min (if filed ∧ priorIncome h ≤ 7871800 then 26295000 else 17529800) a := by
  simp [exemptCents,cents_over]
def withVeteransBenefit (va : Nat) : Postponement.Household :=
  ⟨{adjusted17072:=7000000,additions:=[(.veterans,va)]},none,[]⟩
theorem prior_va (v : Nat) :
    priorIncome (withVeteransBenefit (100*v)) = 7000000 + 100*(v:Int) ∧
    Untaxed.cut false ⟨true,.veterans,false,true,false,v⟩ = 0 := by
  simp [priorIncome,withVeteransBenefit,Postponement.income,Postponement.count,Postponement.deferred,
      Untaxed.cut,Untaxed.offsets]
end TaxLaw.Subclauses
