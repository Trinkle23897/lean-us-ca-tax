import TaxLaw.LicenseExempt
namespace TaxLaw.LicenseFees
open SourceReading Procedure Merchants Lean
def coveredForImprovement (subjectVLF heavyCommercial exemptRegistration nonoperation vc5004 irp : Bool) :=
 subjectVLF && !(heavyCommercial || exemptRegistration || nonoperation || vc5004 || irp)
def tier (dmvValueCents : Nat) :=
 if dmvValueCents<500000 then 0 else if dmvValueCents<2500000 then 1
 else if dmvValueCents<3500000 then 2 else if dmvValueCents<6000000 then 3 else 4
def improvement (year cents : Nat) : Option Nat :=
 let table := if year==2025 then [32,65,129,194,227]
   else if year==2026 then [33,66,132,198,231]
   else if year==2018 || year==2019 then [25,50,100,150,175] else []
 table[tier cents]?
/-- Input in dollars. Output payment periods and allocations in cents. -/
def appropriations (startYear available publicTransitCPIAdjustment : Nat) :=
 let transit := 350000000+publicTransitCPIAdjustment
 let corridor := 250000000
 if startYear<2017 || available<transit+corridor then none
 else some (if startYear==2017 then 6 else 12,transit*70,transit*30,100*corridor,100*(available-transit-corridor))
theorem operating_floor (c : Nat) (h : c≥6000000) : improvement 2025 c = some 227 := by
 have t : tier c=4 := by unfold tier;grind
 simp [improvement,t]
def scope_11050 : Article "CA:11050" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool × Bool × Bool =>
    let (subjectVLF,commercial,pounds,exemptRegistration,nonoperation,vc5004,irp) := q
    coveredForImprovement subjectVLF (commercial && pounds>10000) exemptRegistration nonoperation vc5004 irp)⟩
def annual_11051 : Article "CA:11051" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Bool =>
    let (covered,resident,day,collectionBegun) := q
    covered && resident && day.valid && day.year≥2018 && collectionBegun)⟩
def tiers_11052 : Article "CA:11052" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (year,cents) := q
    improvement year cents)⟩
def projects_11053 : Article "CA:11053" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (start,receiptsAfterAdministration,inflationIncreaseDollars) := q
    appropriations start receiptsAfterAdministration inflationIncreaseDollars)⟩
end TaxLaw.LicenseFees
