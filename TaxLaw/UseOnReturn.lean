import TaxLaw.WageDuty
import TaxLaw.UseWorksheet

namespace TaxLaw.Returns
open Lean SourceReading

inductive PurchaseClass where
  | tangible | registeredMobilehomeOrCoach | vehicleVesselAircraft | lease | registeredConsumerTobacco
  deriving DecidableEq

structure UseItem where
  originalAcceptableSameYear : Bool
  holderOrRegistrantRequired : Bool
  kind : PurchaseClass
  taxStillDue : Bool
  business : Bool
  itemPriceCents : Nat
  tableRequested : Bool
  separateAndReportHalf : Bool

def qualified (s : UseItem) :=
  s.originalAcceptableSameYear && !s.holderOrRegistrantRequired && s.kind == .tangible && s.taxStillDue
def smallItem (s : UseItem) := !s.business && s.itemPriceCents < 100000
def protectedItem (s : UseItem) := smallItem s && s.tableRequested

structure Election where
  cannotRevoke : Bool
  otherHalfUnbound : Bool
  tableBarsAdditionalAssessment : Bool

def reportUse : Article "CA:6452.1" := ⟨direct qualified fun x =>
  Election.mk true x.separateAndReportHalf (protectedItem x)⟩

theorem actual_only (x : UseItem) (h : x.business = true ∨ 100000 ≤ x.itemPriceCents) :
    protectedItem x = false := by
  simp [protectedItem,smallItem]; grind

-- FTB 2025 Form 540, line 91. Once per return, not once per item.
def lookup := California.Sales.personalLookup

structure Applied where
  toUse : Nat
  toIncome : Nat
  useDue : Nat
  incomeDue : Nat
  refund : Nat
  deriving DecidableEq, ToJson, Repr

def applyFirst (payments useTax incomeTax : Nat) : Applied :=
  let usePaid := min payments useTax
  let incomePaid := min (payments-usePaid) incomeTax
  ⟨usePaid,incomePaid,useTax-usePaid,incomeTax-incomePaid,payments-usePaid-incomePaid⟩

theorem balances (p u i : Nat) :
    let v := applyFirst p u i
    v.toUse + v.toIncome + v.refund = p ∧ v.toUse + v.useDue = u ∧
    v.toIncome + v.incomeDue = i ∧ (v.useDue > 0 → v.toIncome = 0) := by
  simp [applyFirst]; omega

inductive UseLine where | owesNone | paidDirect | positive (amount : Nat)
  deriving DecidableEq, ToJson, Repr

structure Timing where
  payments : Nat
  useReported : Nat
  incomeDue : Nat
  paidCDTFADirect : Bool
  taxReceivedOrdinal : Nat
  returnProcessedOrdinal : Nat

def line91 (amount : Nat) (directPayment : Bool) : UseLine :=
  if amount > 0 then .positive amount else if directPayment then .paidDirect else .owesNone

-- Receipt and processing dates here are day ordinals, not YYYYMMDD.
def revise : Article "CA:18510" := ⟨direct (fun _ : Timing => true) fun s =>
  (line91 s.useReported s.paidCDTFADirect,applyFirst s.payments s.useReported s.incomeDue,
    10,max s.taxReceivedOrdinal s.returnProcessedOrdinal + 60)⟩

structure Buyer where
  wages : WagesOnly
  verifiedOriginal540AllPurchasesNonBusinessOrdinarySameYearNoRegistration : Bool
  -- One entry per individual item (not a multi-item invoice).
  purchases : List Retail.Transaction2025
  tableForSmall : Bool
  deriving Repr, ToJson, FromJson

structure WithUse where
  filing : DutyReturn
  actualOutstandingCents : Nat
  tableCoveredCents : Nat
  line : UseLine
  useOnReturn : Nat
  applied : Applied
  deriving Repr, ToJson

def calculateUse (b : Buyer) : Except String WithUse := do
  if !b.verifiedOriginal540AllPurchasesNonBusinessOrdinarySameYearNoRegistration then
    throw "Confirm a timely original return, all items individually listed, no registration requirement or excluded items"
  let f ← withWages b.wages
  let rows ← b.purchases.mapM fun t => do
    if t.site != .purchasedOutsideUsedHere || t.date.year != 2025 ||
        t.paidToOtherState != 0 || t.dischargedUseCents != 0 then
      throw "Only 2025 purchases outside California for California use without tax already collected or paid"
    match t.goods with
    | .ordinary => pure ()
    | _ => throw "Use the separate retail review for special goods"
    let v ← Retail.calculate t
    pure (PurchaseTax.Row.mk v.tax false)
  let ca := f.owner.california
  let sheet ← PurchaseTax.compute91 ca.worldAGI b.tableForSmall rows
  let onReturn := sheet.due
  let withheld := b.wages.first.withheldCA + (b.wages.jointSpouse.map Worker.withheldCA).getD 0
  let income := ca.totalTax.toNat
  let credits := (ca.totalTax-ca.netTax).toNat
  return ⟨f,sheet.actualNetCents,sheet.tableCoveredCents,line91 onReturn false,onReturn,
    applyFirst (withheld+credits) onReturn income⟩

def buyer (table : Bool) : Buyer :=
  let w := {wageOnly 100000 with first := ⟨23,false,100000,0,5056⟩}
  ⟨w,true,[Cases.trigger],table⟩

set_option maxRecDepth 100000 in
theorem use_election :
    (calculateUse (buyer true)).toOption.map (·.applied) = some ⟨11,5045,0,11,0⟩ ∧
    (calculateUse (buyer false)).toOption.map (·.applied) = some ⟨88,4968,0,88,0⟩ := by decide +kernel

end TaxLaw.Returns
