import TaxLaw.ReturnOfTheCompany
import TaxLaw.RentConditions
namespace TaxLaw.BarrierLaw
open Lean
open Passive

/-- One separately tested rental in a continuing real property trade.
    Facts used by §469(f) are measured *after* the owner's basis and
    at-risk tests. Earlier §469 losses have already passed both tests. -/
structure RentalYear where
 key : Nat
 owner : OwnerYear
 oldPassive : Nat
 professionalUS : Bool
 materialHere : Bool
 activeInAllRelevantYears : Bool
 deriving Repr,ToJson,FromJson
structure RentalLine where
 limits : Limited
 stillPassive : Bool
 formerOffset : Nat
 nonpassive : Int
 pool : PassiveItem
 deriving Repr,DecidableEq,ToJson
def rentalLine (ca : Bool) (x : RentalYear) : RentalLine :=
 let a:=limit x.owner
 let now:=a.afterRisk
 if isPassive true true (!ca && x.professionalUS) x.materialHere then
   ⟨a,true,0,0,⟨x.key,x.activeInAllRelevantYears,now-x.oldPassive⟩⟩
 else
   let f:=former now x.oldPassive 0 0
   ⟨a,false,f.useLossHere,f.taxableNonpassive,⟨x.key,x.activeInAllRelevantYears,-(f.previousLossPassive:Int)⟩⟩

def Continuing (ca : Bool) (x : RentalYear) (v : RentalLine) :=
 let net:=v.limits.afterRisk
 v.limits = limit x.owner ∧ v.pool.key=x.key ∧
 v.pool.realtyWithActiveAllApplicableYears=x.activeInAllRelevantYears ∧
 (( (ca ∨ ¬x.professionalUS ∨ ¬x.materialHere) ∧ v.stillPassive ∧
    v.nonpassive=0 ∧ v.formerOffset=0 ∧ v.pool.profitOrLossAfterPrior=net-x.oldPassive) ∨
  (¬ca ∧ x.professionalUS ∧ x.materialHere ∧ ¬v.stillPassive ∧
    v.formerOffset=min net.toNat x.oldPassive ∧
    v.nonpassive+v.formerOffset=net ∧
    v.pool.profitOrLossAfterPrior+x.oldPassive=v.formerOffset))
theorem prior_then_pool (ca : Bool) (x : RentalYear) (v : RentalLine) :
 some (rentalLine ca x)=some v ↔ Continuing ca x v := by
 cases v with
 | mk a b c d e =>
   cases e
   simp only [rentalLine,Continuing,former,Option.some.injEq]
   split <;> simp_all [isPassive] <;> grind
def booked (x : RentalYear) :=
 x.owner.currentNet-x.owner.basisHeld-x.owner.riskHeld-x.oldPassive
def earlyHeld (v : RentalLine) := v.limits.basisSuspended+v.limits.riskSuspended
theorem four_entries (ca : Bool) (x : RentalYear) :
 let v:=rentalLine ca x
 v.nonpassive+v.pool.profitOrLossAfterPrior=booked x+earlyHeld v := by
 have r:=(risk_reconciliation x.owner).1
 obtain ⟨h,_,_,e|e⟩:=(prior_then_pool ca x _).mp rfl <;>
  simp only [earlyHeld,booked] <;> rw [← h] at r <;>omega
def formerSample (pro : Bool) (amount : Int) : RentalYear :=
 ⟨1,normal amount,6000,pro,true,true⟩
end TaxLaw.BarrierLaw
