import TaxLaw.DisasterRelief
namespace TaxLaw.ReceiptsLaw
open Lean
-- Reuse the personal return date validation and exception caps.
-- One distribution, any prior basis allocated to that distribution.
-- Separate cases are required for mixed earnings, aggregation,
-- modification recapture and a §72(t)(6)(B) SIMPLE rollover.
open Early
def screened (w : Early.Withdrawal) : Bool :=
 let h := { Cases.baseline.base.household with
            pensions := w.included, iraDistributions := w.included }
 (Early.calculate h w).toOption.isSome
structure Penalty where
 taxable : Nat
 chargedOn : Nat
 chargePerThousand : Nat
 additionalInMills : Nat
 deriving Repr,ToJson,DecidableEq
def retirementTax (ca : Bool) (w : Early.Withdrawal) : Option Penalty :=
 if !screened w then none else
 let t := assess w
 let n := if ca then w.included - t.caExcludedBasis else w.included
 let u := if ca then t.caBase else t.federalBase
 let r := if ca then (if firstTwo w then 60 else 25) else (if firstTwo w then 250 else 100)
 some ⟨n,u,r,r*u⟩
def Liability (ca : Bool) (w : Early.Withdrawal) (v : Penalty) : Prop :=
 screened w ∧
 (if ca then v.taxable = w.included - w.caBasisRemaining else v.taxable=w.included) ∧
 (if ca ∧ stateWaiver w then v.chargedOn=0 else v.chargedOn=v.taxable-exempt w) ∧
 (if firstTwo w then v.chargePerThousand=(if ca then 60 else 250)
    else v.chargePerThousand=(if ca then 25 else 100)) ∧
 v.additionalInMills=v.chargePerThousand*v.chargedOn
theorem same_plan_rates (ca : Bool) (w : Early.Withdrawal) (v : Penalty) :
 retirementTax ca w = some v ↔ Liability ca w v := by
 cases v;cases ca <;> simp [retirementTax,assess,Liability] <;> grind
theorem after_notice (w : Early.Withdrawal) (v : Penalty) (q : StateNotice)
  (notice : waived q = some true) (paid : q.payment=w.paid)
  (ftb : w.exception = .ftbNotice) (b : retirementTax true w=some v) :
  v.chargedOn=0 ∧ v.additionalInMills=0 := by
 have y := (notice_exception_CA q true).mp notice
 have d := (same_plan_rates true w v).mp b
 simp [paid] at y
 simp [Liability,stateWaiver,ftb] at d
 grind
def earlyWithdrawal (day : Nat) (notice : Bool) : Early.Withdrawal :=
 ⟨.simple ⟨2023,7,3⟩,⟨1980,1,1⟩,⟨2025,7,day⟩,8000,1700,if notice then .ftbNotice else .ordinary⟩
end TaxLaw.ReceiptsLaw
