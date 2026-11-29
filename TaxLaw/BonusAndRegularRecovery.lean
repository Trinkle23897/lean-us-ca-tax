import TaxLaw.PurchasesAndVehicleLimits
namespace TaxLaw.ExpenseLaw
open Lean
open Machine (Choice Ledger)
open California (Date)

/-- P.L. 119-21 §70301. Qualified property supplied after
    the relevant written-contract, ADS and acquisition tests;
    calendar 2025, excluding plants and elections under (n). -/
structure SpecialAllowance where
   deemedAcquired : Date
   inService : Date
   longerOrAircraft : Bool
   election : Choice
   deriving Repr, ToJson, FromJson

def yearAndContract (x : SpecialAllowance) :=
   x.deemedAcquired.valid && x.inService.valid2025 && x.deemedAcquired.stamp>20170927 &&
   x.deemedAcquired.stamp≤x.inService.stamp &&
     (x.election != .transition || x.deemedAcquired.stamp>20250119)

def percentage168 (ca : Bool) (x : SpecialAllowance) :=
   if !yearAndContract x then none
   else some (if ca then 0 else Machine.bonusRate x.deemedAcquired.stamp x.election x.longerOrAircraft)

def SpecialRate (ca : Bool) (x : SpecialAllowance) (v : Nat) :=
    yearAndContract x ∧
    (((ca ∨ x.election=.electOut) ∧ v=0) ∨
     (¬ca ∧ x.election≠.electOut ∧
      ((x.deemedAcquired.stamp>20250119 ∧ x.election=.ordinary ∧ v=100) ∨
       ((x.deemedAcquired.stamp≤20250119 ∨ x.election=.transition) ∧
           v=if x.longerOrAircraft then 60 else 40))))

theorem exact_transition (ca : Bool) (x : SpecialAllowance) (v : Nat) :
   percentage168 ca x=some v ↔ SpecialRate ca x v := by
  unfold percentage168 SpecialRate Machine.bonusRate
  cases x.election <;> simp <;> grind

def lastThree (paid : Nat × Nat) : Option Bool :=
   if paid.2>paid.1 then none else some (decide (5*paid.2>2*paid.1))

theorem more_than_forty (x : Nat × Nat) (v : Bool) :
   lastThree x=some v ↔ x.2≤x.1 ∧ (v ↔ Machine.midQuarter x.1 x.2) := by
   cases v <;> simp [lastThree,Machine.midQuarter] <;> omega

def sameMachine (day : Nat) : SpecialAllowance := ⟨⟨2025,1,day⟩,⟨2025,7,1⟩,false,.ordinary⟩

theorem start_before_day_changes_bonus :
   percentage168 false (sameMachine 19)=some 40 ∧ percentage168 false (sameMachine 20)=some 100 ∧
   percentage168 true (sameMachine 20)=some 0 := by decide +kernel

/-- Half-year accrual, seven-year life. Immediate and suspended
    §179 cost both leave basis before bonus and regular charges. -/
def RecoveryLedger (basis immediate suspended pct step : Nat) (q : Ledger) :=
  let depreciable := basis - immediate - suspended
  q.immediate=immediate ∧ q.suspended=suspended ∧
  q.bonus=min depreciable ((depreciable*pct+50)/100) ∧
  q.ordinary=min (depreciable-q.bonus) (((depreciable-q.bonus)*step+14)/28) ∧
  Machine.total q+q.suspended+q.left=basis

theorem order_of_basis_reductions (b i s pct u : Nat) (x : Ledger) (fits : i+s≤b) :
   Machine.book b i s pct u=x ↔ RecoveryLedger b i s pct u x := by
  obtain ⟨j,k,m,n,left⟩ := x
  simp [Machine.book,RecoveryLedger,Machine.total];grind
end TaxLaw.ExpenseLaw
