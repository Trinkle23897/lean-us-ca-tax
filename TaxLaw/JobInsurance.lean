import TaxLaw.FamilyImposition
import TaxLaw.BenefitIncome
namespace TaxLaw.ReceiptsLaw
open Lean
open Benefits
deriving instance Repr,ToJson,FromJson for Jobless, Receipts
-- Test inclusion under §85 only. Other authorities may apply to
-- items outside the section. In 2020 MAGI is computed without §85,
-- after §§86,135,137,219,221,222,469. CA removes the §85 amount.
def measure85 (ca : Bool) (x : Jobless) : Option Nat :=
  if !(x.beginsYear == 2020 || x.beginsYear == 2025) || (!x.joint && x.spouse != 0) then none
  else some (if ca || !x.individual || !x.usOrStateCompensation then 0 else compensation x)
def unemploymentTest (ca : Bool) (x : Jobless) (n : Nat) :=
  (x.beginsYear = 2020 ∨ x.beginsYear = 2025) ∧ (x.joint ∨ x.spouse = 0) ∧
  (if ca ∨ ¬x.individual ∨ ¬x.usOrStateCompensation then n = 0
   else if x.beginsYear = 2020 ∧ x.agiWithout85AfterListedSections < 150000 then
     n+min 10200 x.head+min 10200 x.spouse = x.head+x.spouse
   else n = x.head+x.spouse)
theorem ceiling_for_each (ca : Bool) (x : Jobless) (v : Nat) :
   measure85 ca x = some v ↔ unemploymentTest ca x v := by
   simp [measure85,unemploymentTest,compensation,pandemic,excess,gross]
   grind
def benefit85 (year : Nat) (other : Int) : Jobless := ⟨true,true,year,true,16000,1000,other⟩

-- For §86(d)(5), §708 benefit checks delivered early are deemed
-- received in the next month. Ordinary checks keep their receipt date.
structure Delivery where
   receipt : California.Date
   monthIssuedFor : California.Date
   earlyUnder708 : Bool
   deriving Repr,ToJson,FromJson
def monthNumber (d : California.Date) := 12*d.year+d.month-1
def monthOfReceipt (x : Delivery) : Option (Nat × Nat) :=
  if !(x.receipt.valid && x.monthIssuedFor.valid) ||
    (x.earlyUnder708 && monthNumber x.receipt > monthNumber x.monthIssuedFor) then none
  else if !x.earlyUnder708 then some (x.receipt.year,x.receipt.month)
  else let d := x.monthIssuedFor
       if d.month == 12 then some (d.year+1,1) else some (d.year,d.month+1)
theorem year_at_month_end (x : Delivery) (v : Nat × Nat) :
   monthOfReceipt x = some v ↔ x.receipt.valid ∧ x.monthIssuedFor.valid ∧
   (x.earlyUnder708 → monthNumber x.receipt ≤ monthNumber x.monthIssuedFor) ∧
   1 ≤ v.2 ∧ v.2 ≤ 12 ∧
   12*v.1+v.2-1 = if x.earlyUnder708 then monthNumber x.monthIssuedFor+1 else monthNumber x.receipt := by
   have f (d : California.Date) : d.valid → 1 ≤ d.month ∧ d.month ≤ 12 := by
      simp [California.Date.valid];grind
   have a := f x.receipt
   have b := f x.monthIssuedFor
   cases v
   simp [monthOfReceipt,monthNumber];grind
def beforeJanuary : Delivery := ⟨⟨2025,12,31⟩,⟨2025,12,1⟩,true⟩
end TaxLaw.ReceiptsLaw
