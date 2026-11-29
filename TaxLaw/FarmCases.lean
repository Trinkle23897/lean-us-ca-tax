import TaxLaw.FarmVerification
namespace TaxLaw.Growers
open Lean
def award (dividend amount : Nat) : Notice :=
  let d : California.Date := ⟨2025,3,15⟩
  let cash : Patron.Payment := ⟨true,true,true,dividend,0,0,false,false,0,d⟩
  ⟨2024,.dividend cash,.nonCorporate,false,d,d,d,⟨2026,2,2⟩,dividend,1080,amount,true⟩

def farmer (allocated : Bool) (wages : Nat) : Farm :=
  let sample := Cases.baseline
  let base := {sample with base := {sample.base with household := {sample.base.household with wages := 40000}}}
  ⟨base,false,corn 300000 1200000 (if allocated then 108000 else 0),
    award 9000 (if allocated then 1080 else 0),81000,30000,wages,[],none,true⟩

def lowReceipts : Farm :=
  let f := farmer true 0
  let x := f.before
  let small := {x.base.household with wages := 0}
  {f with before := {x with base := {x.base with household := small}},
          outsideSales := 9000, expensesBeforeHalfSE := 500}

def yearConflict : Farm :=
  let f := farmer true 0
  {f with reported := {f.reported with
      yearCoop := 2025,mail := ⟨2025,12,31⟩,noticeReceived := ⟨2026,1,3⟩}}

theorem example_seven :
    qualifying (farmer true 12000).seller (farmer true 12000).reported = 9000 ∧
    designated (farmer true 12000).seller (farmer true 12000).reported = 1080 ∧
    commonYear yearConflict.reported = none := by decide +kernel
end TaxLaw.Growers
