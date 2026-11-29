import TaxLaw.PartnershipPools
namespace TaxLaw.BarrierLaw
open Lean
open Passive
-- All facts are conditional on the activity and the particular
-- transferred interest. Losses before passive limits (basis
-- or at-risk carry) do not belong in this balance.
def TaxableRelease (ca : Bool) (x : Exit) (loss : Nat) (net : Int) (v : Release) :=
 let other:=(if x.publiclyTraded then 0 else x.otherPassiveNet)+x.priorIncomeRequiredByAntiavoidance
 let gain:=if ca then (other+net.toNat).toNat else other.toNat+net.toNat
 v.nonpassiveExcess+v.inPassiveNetting=loss+(-net).toNat ∧
 v.inPassiveNetting=min gain (v.nonpassiveExcess+v.inPassiveNetting)
theorem net_of_others (ca : Bool) (x : Exit) (loss later denied basis unusable : Nat)
  (net : Int) (v : Release) :
 sold ca x loss later denied basis unusable net=v ↔
  TaxableRelease ca x loss net v ∧ v.deferredForLaterInstallments=later ∧ v.neverDeductLoss=denied ∧
  v.increaseBasis=basis ∧ v.neverUseCredit=unusable := by
 cases v;cases ca <;>simp only [sold,divest,TaxableRelease,Bool.false_eq_true,↓reduceIte,Release.mk.injEq] <;>omega
def ReleaseConditions (ca : Bool) (x : Exit) (v : Release) :=
 let loss:=x.currentPlusCarriedLoss
 x.passiveNowOrEarlier ∧ match x.mode with
 | .gift | .trustEstateDistribution => v=⟨0,0,0,loss,loss,0⟩
 | .taxable all related later =>
    wholeInterest x ∧ all ∧ (¬related ∨ later) ∧
    TaxableRelease ca x loss (x.dispositionNet-restoration x) v ∧
    v.deferredForLaterInstallments=0 ∧ v.neverDeductLoss=0 ∧
    v.increaseBasis=restoration x ∧ v.neverUseCredit=v.increaseBasis
 | .death toHeir =>
    wholeInterest x ∧ v.neverDeductLoss=min loss (toHeir-x.adjustedBasisBeforeTransfer) ∧
    TaxableRelease ca x (loss-v.neverDeductLoss) 0 v ∧
    v.deferredForLaterInstallments=0 ∧ v.increaseBasis=0 ∧ v.neverUseCredit=0
 | .installment unrelated total prior now =>
    let remaining:=total-prior
    let share:=min loss ((loss*now+remaining/2)/remaining)
    wholeInterest x ∧ unrelated ∧ remaining>0 ∧ now≤remaining ∧
    x.dispositionNet=0 ∧ x.otherPassiveNet=0 ∧ restoration x=0 ∧
    TaxableRelease ca x share 0 v ∧ v.deferredForLaterInstallments+share=loss ∧
    v.neverDeductLoss=0 ∧ v.increaseBasis=0 ∧ v.neverUseCredit=0
theorem five_dispositions (ca : Bool) (x : Exit) (v : Release) :
 transfer ca x=some v ↔ ReleaseConditions ca x v:=by
 cases s:x.mode <;>simp [transfer,ReleaseConditions,s,net_of_others] <;>grind
def giftBasis (loss : Nat) := {caseExit .gift with currentPlusCarriedLoss:=loss}
def termsOfSale (related : Bool) :=
 {caseExit (.taxable true related false) with
   dispositionNet:=15000,otherPassiveNet:= -12000,
   unusedBasisReducingCredit:=5000,electIncreaseForCredit:=true}
structure LeftFromOld where
 nonpassiveNow : Int
 heldAsPassive : Nat
 taxHereAfterUse : Nat
 carriedCredit : Nat
 deriving Repr,ToJson,FromJson
def stillUnused (x : LeftFromOld) :=
 former x.nonpassiveNow x.heldAsPassive x.taxHereAfterUse x.carriedCredit
theorem remaining_items (x : LeftFromOld) (v : Former) :
 some (stillUnused x)=some v ↔
 v.useLossHere=min x.heldAsPassive x.nonpassiveNow.toNat ∧
 v.previousLossPassive+v.useLossHere=x.heldAsPassive ∧
 v.taxableNonpassive+v.useLossHere=x.nonpassiveNow ∧
 v.useCreditHere=min x.carriedCredit x.taxHereAfterUse ∧
 v.previousCreditPassive+v.useCreditHere=x.carriedCredit:=by
 cases v;simp only [stillUnused,former,Option.some.injEq,Former.mk.injEq];omega
end TaxLaw.BarrierLaw
