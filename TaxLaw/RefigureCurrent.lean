import TaxLaw.PaidBack
namespace TaxLaw.Assess
open Lean
open Personal
-- Federal personal repayments not above $3,000 cannot be added
-- as miscellaneous itemized deductions in 2025. CA uses a 2% floor.
def schedule16 (q : PaidBack) (s : Bool) :=
   let n := amountPaid q s
   if n > 300000 then (n+50)/100 else 0
def line21 (q : PaidBack) :=
   let n := amountPaid q true
   if n ≤ 300000 then (n+50)/100 else 0
def stateItems (q : PaidBack) (base : California.ItemInputs) :=
  {base with otherBeforeLimit:=base.otherBeforeLimit+schedule16 q true,
             miscSubjectToFloor:=base.miscSubjectToFloor+line21 q}
def stateWith (q : PaidBack) (p : Prepared) :=
   {p with state:={p.state with items:=stateItems q p.state.items}}
def usWith (q : PaidBack) (p : Prepared) (itemize : Bool) :=
   federalWithLine16 (some (schedule16 q false)) none 0 health2025 q.household p itemize
def currentWith (q : PaidBack) (p : Prepared) :=
   combineElections q.household (stateWith q p) (usWith q p)
theorem payment_not_twice (q : PaidBack) :
   schedule16 q true + line21 q = (amountPaid q true+50)/100 ∧
   (schedule16 q true = 0 ∨ line21 q = 0) := by
  simp only [schedule16,line21];split <;> grind
theorem protected_agi (q : PaidBack) (p : Prepared) (us ca : Bool) :
    (usWith q p us).line.agi = (federal q.household p ca).line.agi ∧
    (usWith q p us).line.taxableSocialSecurity = (federal q.household p ca).line.taxableSocialSecurity ∧
    (usWith q p us).line.itemized = (federal q.household p us).line.itemized + schedule16 q false :=
    ⟨rfl,rfl,rfl⟩
theorem state_either_path (q : PaidBack) (p : Prepared) (it c : Bool) (base : Prepared) :
    (finish q.household base (federal q.household p it)).california =
    (finish q.household base (usWith q p c)).california := by
  simp only [finish,(protected_agi q p c it).1,(protected_agi q p c it).2.1]

-- Limit the end-to-end comparison to ordinary income and resident
-- returns. Refundable credits, alternative minimum or other taxes
-- that could change the appropriate comparison need a separate run.
def taxAt (s : Bool) (p : Output) :=
   (if s then p.california.totalTax else p.federal.line.incomeTaxAfterCredits).toNat
def incomeOnly (a : Output) :=
   a.federal.line.amt == 0 && a.california.amt == 0 && a.california.otherTaxes == 0 &&
   a.california.behavioralHealthTax == 0 && a.federal.line.netTax == (taxAt false a : Int) &&
   a.federal.line.totalTax == (taxAt false a : Int) &&
   a.california.netTax == (taxAt true a : Int) && a.california.totalTax == (taxAt true a : Int)
def earlier (s : Bool) (q : PaidBack) : YearEffect :=
   let start := priorFacts s q.previousYear
   ⟨2024,if s then .personalCalifornia else .chapterOne,
     liability24 s start 0,liability24 s start (amountPaid q s),true,[]⟩
def twoYears (s : Bool) (q : PaidBack) (a b : Output) : Restore :=
  ⟨paidBasis s q.repaid,taxAt s b,taxAt s a,[earlier s q],[],[],0,true,false⟩
theorem comparison_well_formed (s : Bool) (q : PaidBack) (a b : Output)
    (drop : (earlier s q).adjustedTax ≤ (earlier s q).reportedTax) :
    knownAmounts s (twoYears s q a b) ∧
    priorAmount (twoYears s q a b) = (earlier s q).reportedTax - (earlier s q).adjustedTax := by
  have checked : rowValid s true (earlier s q) := by cases s <;> rfl
  have prev : (earlier s q).year = 2024 := rfl
  simp [twoYears,knownAmounts,clean,decrease,noRepeat,checked,prev,priorAmount,drop];rfl
end TaxLaw.Assess
