import TaxLaw.UseOnReturn
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Returns
deriving instance Repr, FromJson, ToJson for PurchaseClass, UseItem

structure Consumption where
  periodBegan : Date
  incurredOn : Date
  item : UseItem
  electedOnOriginal : Bool
  acceptableReturnRequired : Bool
  holdsDirectPermit : Bool
  registeredOrMustRegister : Bool
  deriving Repr, ToJson, FromJson

inductive Destination where
  | noNewRemittance
  | incomeReturn (halfOnly otherHalfFree tableBarsNewAssessment : Bool)
  | departmentBy (nominal : Date)
  | applicableRegularProcedure
  deriving Repr, ToJson, DecidableEq

def eligibleReturn (x : Consumption) := qualified x.item
-- §6452.2(b)(2) joins the two registration negatives with "or".
-- Mixed cases on that route require an independent eligibility finding.
def uncertainRegistration (x : Consumption) :=
  !eligibleReturn x && !x.acceptableReturnRequired &&
    x.holdsDirectPermit  !=  x.registeredOrMustRegister

def useDestination (k : String) (x : Consumption) : Option (Resolution Destination) := do
  guard (k=="6452.2" && x.periodBegan.valid && x.incurredOn.valid &&
         x.periodBegan.stamp ≥ 20120101 && x.incurredOn.stamp ≥ x.periodBegan.stamp)
  guard (!x.electedOnOriginal || eligibleReturn x)
  let available := x.item.taxStillDue && x.item.kind == .tangible
  guard (!(available && uncertainRegistration x))
  let direct := eligibleReturn x ||
    (!x.acceptableReturnRequired && !x.holdsDirectPermit && !x.registeredOrMustRegister)
  return ⟨available && direct,x.electedOnOriginal,
    if x.item.taxStillDue then .applicableRegularProcedure else .noNewRemittance,
    .departmentBy ⟨x.incurredOn.year+1,4,15⟩,
    .incomeReturn x.item.separateAndReportHalf x.item.separateAndReportHalf (protectedItem x.item)⟩

def calendarBuyer (elect : Bool) : Consumption :=
  ⟨⟨2025,1,1⟩,⟨2025,4,30⟩,⟨true,false,.tangible,true,false,90000,elect,false⟩,
   elect,true,false,false⟩

theorem direct_or_elected :
  resolve (useDestination "6452.2") (calendarBuyer false)=some (.departmentBy ⟨2026,4,15⟩) ∧
  resolve (useDestination "6452.2") (calendarBuyer true)=some (.incomeReturn false false true) ∧
  resolve (useDestination "6452.2")
    {calendarBuyer false with item:={ (calendarBuyer false).item with kind:=.lease }} =
      some .applicableRegularProcedure := by decide +kernel

/-- A 2025 wage-only original return with qualified purchases. Compare the
    actual tax for direct payment to the election on the income tax return. -/
structure Posting where
  federalNet : Int
  californiaIncomeNet : Int
  recordedOn91 : UseLine
  form540 : Applied
  separateCDTFACents : Nat
  separateNominalDate : Option Date
  deriving Repr, ToJson, DecidableEq

def accountFor (federal state : Int) (resources income useDollars actualCents : Nat)
    (elect : Bool) : Posting :=
  if elect then
    ⟨federal,state,line91 useDollars false,applyFirst resources useDollars income,0,none⟩
  else
    ⟨federal,state,if actualCents>0 then .paidDirect else .owesNone,
     applyFirst resources 0 income,actualCents,
     if actualCents>0 then some ⟨2026,4,15⟩ else none⟩

theorem payment_is_allocated_once (f c : Int) (p i u n : Nat) (elect : Bool) :
    let a := accountFor f c p i u n elect
    a.form540.toUse + a.form540.toIncome + a.form540.refund=p ∧
    a.form540.toIncome + a.form540.incomeDue=i ∧
    a.form540.toUse + a.form540.useDue=(if elect then u else 0) ∧
    a.separateCDTFACents=(if elect then 0 else n) := by
  cases elect <;> simp [accountFor,applyFirst] <;> omega

theorem qualified_direct_payment (k : String) (x : Consumption) (v : Destination) :
    resolve (useDestination k) x=some v ↔ permits (useDestination k) x v :=
  prescribed_effect (useDestination k) x v
end TaxLaw.ReturnsAndCollectionLaw
