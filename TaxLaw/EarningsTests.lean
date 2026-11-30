import TaxLaw.ReadingEveryParagraph
import TaxLaw.Paycheck
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open TaxCode.Individual

/-- Apply to one federal return. Only a joint return can have a second earner.
    Income inclusions and employment-authorized SSNs are independently tested per worker. -/
inductive Earners where
  | unmarried (person : ExtraPay.Worker)
  | separate (person : ExtraPay.Worker)
  | joint (first second : ExtraPay.Worker)
  deriving Repr,FromJson,ToJson

structure ReturnAGI where
  agi : Int
  excluded911 : Nat := 0
  excluded931 : Nat := 0
  excluded933 : Nat := 0
  deriving Repr,FromJson,ToJson

def ReturnAGI.withExclusions (a : ReturnAGI) :=
  a.agi + a.excluded911 + a.excluded931 + a.excluded933

structure EarnedPay where
  startingYear : Nat
  returnIncome : ReturnAGI
  earners : Earners
  deriving Repr,FromJson,ToJson

def payPair (e : EarnedPay) : ExtraPay.Pair :=
  let m := e.returnIncome.withExclusions
  match e.earners with
  | .unmarried w => ⟨e.startingYear,.single,w,none,m⟩
  | .separate w => ⟨e.startingYear,.mfs,w,none,m⟩
  | .joint w s => ⟨e.startingYear,.mfj,w,some s,m⟩

def eligibleYears (e : EarnedPay) := 2025 ≤ e.startingYear && e.startingYear ≤ 2028
def payAllowance (isTip : Bool) (e : EarnedPay) :=
  if eligibleYears e then ExtraPay.permitted isTip (payPair e) else 0

def capForPay (isTip : Bool) (filing : Filing) : Int :=
  if isTip then 25000 else B.overtimeCap filing
def selectedPay (isTip : Bool) (e : EarnedPay) : Int :=
  let amounts := ExtraPay.combined (payPair e)
  if isTip then amounts.1 else amounts.2

theorem schedule_1a_order (isTip : Bool) (q : EarnedPay) :
    payAllowance isTip q =
       if eligibleYears q && (payPair q).filing  !=  .mfs then
         max 0 (min (selectedPay isTip q) (capForPay isTip (payPair q).filing) -
                  B.tipsReduction (payPair q).filing (payPair q).modifiedAGI)
       else 0 := by
  cases isTip <;> by_cases h : eligibleYears q = true <;>
    by_cases m : (payPair q).filing = .mfs <;>
    simp [payAllowance,ExtraPay.permitted,selectedPay,capForPay,B.overtimeDeduction,B.tipsDeduction,h,m]

theorem reductions_use_full_thousands (f : Filing) (n remainder : Nat) (small : remainder < 1000) :
    B.tipsReduction f (B.tipsThreshold f + 1000*(n:Int) + remainder) = 100*(n:Int) := by
  unfold B.tipsReduction
  omega

def tippedBusinesses : EarnedPay :=
  let receipts := fun amount => [ExtraPay.server amount]
  let jobs : List ExtraPay.Service := [⟨receipts 14000,some (-1000)⟩,⟨receipts 30000,some 26000⟩]
  ⟨2025,⟨145999,5000,0,0⟩,.unmarried ⟨true,jobs,[]⟩⟩

def paidPremiums : EarnedPay :=
  let fromWork : ExtraPay.Shift := ⟨true,true,false,.entireDouble,32000⟩
  ⟨2025,⟨150000,0,0,1000⟩,.unmarried ⟨true,[],[fromWork,{fromWork with qualifiedTip := true}]⟩⟩

theorem separate_then_phase_down :
    payAllowance true tippedBusinesses = 25000 ∧
    payAllowance true {tippedBusinesses with returnIncome := ⟨146000,5000,0,0⟩} = 24900 ∧
    payAllowance false paidPremiums = 7900 :=
  by decide +kernel
end TaxLaw.HouseholdCreditsLaw
