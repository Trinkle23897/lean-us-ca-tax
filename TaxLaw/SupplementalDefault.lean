import TaxLaw.SupplementCollection
import TaxLaw.BusinessDays
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Supp (Lien Split)
deriving instance Repr, ToJson, FromJson for Lien
deriving instance Repr, ToJson, DecidableEq for Split

structure Installment where
  billMailed : Date
  second : Bool
  legalAndOrdinanceClosures : List Date
  nextBusinessDayClosesMinute : Nat
  paidOn : Date
  paidAtMinute : Nat
  taxCents : Nat
  actualNoticeCost : Nat
  collectorAddressFailureProved : Bool
  localCancellationDulyGranted : Bool
  deriving Repr, ToJson, FromJson

structure CollectionDate where
  due : Date
  nominal : Date
  openThrough : Date
  minute : Nat
  penaltyCents : Nat
  maximumCostCents : Nat
  deriving Repr, ToJson, DecidableEq

def billTimes (x : Installment) : Option CollectionDate := do
  guard (x.billMailed.valid2025 && x.paidOn.valid && x.billMailed.stamp≤x.paidOn.stamp &&
       x.paidAtMinute<1440 && x.nextBusinessDayClosesMinute<1440 && x.taxCents>0 &&
       x.legalAndOrdinanceClosures.all Date.valid)
  let pair := Supp.installments x.billMailed
  let nominal := if x.second then pair.2 else pair.1
  let firstOpen ← Returns.following nominal x.legalAndOrdinanceClosures
  let untilMinute := if firstOpen == nominal then 1020 else max 1020 x.nextBusinessDayClosesMinute
  let (penalty,limit) := Supp.costs
    ⟨x.billMailed,x.paidOn,firstOpen,x.paidAtMinute > untilMinute,x.taxCents,x.second,
     x.actualNoticeCost,x.collectorAddressFailureProved,x.localCancellationDulyGranted⟩
  return ⟨x.billMailed,nominal,firstOpen,untilMinute,penalty,limit⟩

inductive AfterLevy where
  | clock (x : Installment)
  | costs (coveredSeparateValuation secondDelinquent : Bool) (actual : Nat)
  | unpaid (supplemental realPropertyLien secondThenUnpaidAtPublishedCutoff : Bool)
           (remainsUnpaidAtJuly alreadyDefaulted possessory : Bool) (year : Nat)
  | title (x : Lien) (delinquent : Bool)
  deriving Repr, ToJson, FromJson

inductive Liability where
  | outside
  | collect (clock : CollectionDate)
  | chargeUpToEvenWithoutRollValue (cents : Nat)
  | apply3436 (defaultAt0001 : Option Date)
  | lienAllocation (amounts : Split) (mayUseUnsecuredCollection : Bool)
  deriving Repr, ToJson, DecidableEq

def defaultAtJuly (unpaid already possessory : Bool) (year : Nat) :=
  if unpaid && !already && !possessory then some (Date.mk year 7 1) else none

def unpaidRule (k : String) : AfterLevy → Option (Resolution Liability)
  | .clock x => do
    guard (k=="75.52")
    let c ← billTimes x
    return .onlyWhen true .outside (.collect c)
  | .costs covered second actual => do
    guard (k=="2621")
    return .onlyWhen (covered && second) .outside (.chargeUpToEvenWithoutRollValue (min actual 5500))
  | .unpaid onSup real failed owes prior pi year => do
    guard (k=="3436" || (k=="75.53" && onSup))
    guard (year≥2025)
    return .onlyWhen (real && (!onSup || failed)) .outside
                    (.apply3436 (defaultAtJuly owes prior pi year))
  | .title x wasLate => do
    guard (k=="75.54" && x.initial.valid2025 && (wasLate || !x.unpaidAfterSecondAtDefault))
    guard (x.subsequentBeforeBill.all (fun d => d.valid && x.initial.stamp≤d.stamp))
    return .onlyWhen true .outside
           (.lienAllocation (Supp.unsecured x) (x.noRealPropertyLien && wasLate))

theorem default_conditions (owed prior lease : Bool) (year : Nat) :
   (defaultAtJuly owed prior lease year).isSome ↔ owed ∧ prior=false ∧ lease=false := by
  simp [defaultAtJuly,and_assoc]

theorem former_and_present (x : Lien) (h : x.noRealPropertyLien = false)
    (d : Date) (sold : x.subsequentBeforeBill = some d) :
    let s := Supp.unsecured x
    s.lienFrom = some d ∧ s.securedBalance = (x.initialAmount:Int) +
                       x.subsequentNetChange - s.unsecuredCents := by
  obtain ⟨whenLien,equal⟩ := Supp.before_billing x h d sold
  exact ⟨whenLien,by omega⟩

def firstSaturday (minute : Nat) : Installment :=
  ⟨⟨2025,4,30⟩,false,[⟨2025,6,2⟩],1080,⟨2025,6,3⟩,minute,17500,6500,false,false⟩

def shortFebruary (day : Nat) : AfterLevy :=
  .clock {firstSaturday 900 with billMailed := ⟨2025,1,31⟩, paidOn := ⟨2025,3,day⟩}

def soldBeforeBill (nextMonth : Bool) : AfterLevy :=
  .title ⟨false,⟨2025,9,2⟩,some ⟨2025,9,20⟩,nextMonth,170000,9382,-30000,false⟩ false

set_option maxRecDepth 28000 in
theorem saturday_and_closure :
    (billTimes (firstSaturday 1080)).map CollectionDate.penaltyCents = some 0 ∧
    (billTimes (firstSaturday 1081)).map CollectionDate.penaltyCents = some 1750 := by
  decide +kernel

theorem overdue_consequences (k : String) (x : AfterLevy) (v : Liability) :
    resolve (unpaidRule k) x=some v ↔ permits (unpaidRule k) x v :=
  prescribed_effect (unpaidRule k) x v
end TaxLaw.RealEstateLaw
