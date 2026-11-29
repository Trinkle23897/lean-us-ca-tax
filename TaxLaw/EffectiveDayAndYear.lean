import TaxLaw.TheTaxablePeriod
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
open Conform (Dates Recognition)
deriving instance Repr,DecidableEq,ToJson,FromJson for Recognition
structure Method where
  accounting : Recognition
  paid : Option Date
  incurredOrAccrued : Option Date
  designatedByOtherMethod : Option Date
  deriving Repr,ToJson,FromJson
def assignedPeriod (x : Method) :=
  (Conform.paidUnder x.accounting x.paid x.incurredOrAccrued x.designatedByOtherMethod).filter Date.valid
theorem method_controls (x : Method) (d : Date) :
  assignedPeriod x=some d ↔ d.valid ∧
    ((x.accounting=.cash ∧ x.paid=some d) ∨
     (x.accounting=.accrual ∧ x.incurredOrAccrued=some d) ∨
     (x.accounting=.regulated ∧ x.designatedByOtherMethod=some d)) := by
  cases a:x.accounting <;> simp [assignedPeriod,a,Conform.paidUnder] <;>grind
def firstYears (receivedOrAccrued : Date) :=
 if receivedOrAccrued.valid then some (decide (receivedOrAccrued.stamp ≥ 19350101)) else none
theorem distinguished_income (x : Date) (v : Bool) :
 firstYears x=some v ↔ x.valid ∧ (v=false ↔ x.stamp<19350101) := by
  unfold firstYears;grind

def fromJanuary (company : Bool) (p : Dates) :=
 if Conform.validDates p then some (Conform.effective company p) else none
theorem act_timing (company : Bool) (p : Dates) (v : Bool) :
  fromJanuary company p=some v ↔ Conform.validDates p ∧
   (p.specificRule=some v ∨ (p.specificRule=none ∧
    ((Conform.taxDate company p ∧ (v=true ↔ p.actEffective.year≤p.taxableYearStarts.year)) ∨
     (¬Conform.taxDate company p ∧ (v=true ↔ p.actEffective.stamp≤p.occurrence.stamp))))) := by
  cases e:p.specificRule <;> simp [fromJanuary,Conform.effective,e] <;>grind
theorem both_parts (p : Dates) (v : Bool) (e : p.specificRule=some v) :
    fromJanuary true p=fromJanuary false p := by
  simp [fromJanuary,Conform.effective,e]

inductive Series where
 | allUrbanOriginal | allUrbanRentalEquivalent
 deriving Repr,DecidableEq,ToJson
def annualIndex (p : Nat × Bool) : Option Series :=
 if p.2 then none else if p.1<1984 then some .allUrbanOriginal else some .allUrbanRentalEquivalent
theorem cpi_replacement (p : Nat × Bool) (v : Series) :
  annualIndex p=some v ↔ ¬p.2 ∧
  ((p.1<1984 ∧ v=.allUrbanOriginal) ∨ (1984≤p.1 ∧ v=.allUrbanRentalEquivalent)) := by
  unfold annualIndex;grind
end TaxLaw.ConstructionLaw
