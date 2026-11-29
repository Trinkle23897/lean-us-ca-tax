import TaxLaw.CreditForFinancedProperty
namespace TaxLaw.BarrierLaw
open Lean
open Passive
deriving instance ToJson for Update
structure DebtChange where
 serviceYear : Nat
 oldAmount : Nat
 observedAmount : Nat
 dueToSurrender : Nat
 debtIncurred : California.Date
 transferOrAgreement : California.Date
 dueToEvidenceTransfer : Nat
 recomputedDecreaseInPriorAllowedCredit : Option Nat
 section46and47PriorLawDeterminations : Bool
 deriving Repr,FromJson,ToJson
-- No leap-day convention is inferred. This question assumes
-- the earliest transfer or binding agreement is identified.
def anniversary (x : DebtChange) := {x.debtIncurred with year:=x.debtIncurred.year+1}
def inYears (x : DebtChange) :=
 x.section46and47PriorLawDeterminations && 0<x.serviceYear && x.serviceYear<2025 &&
 (x.dueToEvidenceTransfer==0 ||
  (x.debtIncurred.valid && x.transferOrAgreement.valid && x.transferOrAgreement.year≤2025 &&
   x.debtIncurred.stamp≤x.transferOrAgreement.stamp && (anniversary x).valid))
def exceptedTransfer (x : DebtChange) :=
 if (anniversary x).stamp<x.transferOrAgreement.stamp then x.dueToEvidenceTransfer else 0
def revised (x : DebtChange) :=
 let ignored:=exceptedTransfer x
 let rising:=x.observedAmount+x.dueToSurrender>x.oldAmount+ignored
 if inYears x && (!rising || x.recomputedDecreaseInPriorAllowedCredit.isSome) then
  financedLater x.serviceYear 2025 x.oldAmount x.observedAmount x.dueToSurrender
   ignored (x.recomputedDecreaseInPriorAllowedCredit.getD 0)
 else none
def RetroactiveBase (x : DebtChange) (v : Update) :=
 inYears x ∧ v.serviceYear=x.serviceYear ∧ v.effectYear=2025 ∧
 v.creditBaseChange+x.observedAmount+x.dueToSurrender=(x.oldAmount:Int)+exceptedTransfer x ∧
 (if v.creditBaseChange<0 then
      x.recomputedDecreaseInPriorAllowedCredit=some v.additionalTaxIneligibleAsCreditBase
  else v.additionalTaxIneligibleAsCreditBase=0)
theorem recapture_at_transfer (x : DebtChange) (v : Update) :
 revised x=some v ↔ RetroactiveBase x v := by
 have h : inYears x → x.serviceYear<2025:=by simp [inYears];grind
 cases v
 simp only [revised,RetroactiveBase,financedLater]
 cases x.recomputedDecreaseInPriorAllowedCredit <;>simp <;>grind
def assignment (d : Nat) : DebtChange :=
 ⟨2024,10000,20000,0,⟨2024,4,1⟩,⟨2025,4,d⟩,10000,some 3000,true⟩
end TaxLaw.BarrierLaw
