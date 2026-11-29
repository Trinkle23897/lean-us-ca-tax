import TaxLaw.AccessCredit

namespace TaxLaw.Incentives
open SourceReading Lean
open California (Date)

/-- A duration counts succeeding taxable years, not the year of origin.
    None means no statutory limit in the specified subsection. -/
structure Allowed where
  earned : Nat
  normalCarryYears : Option Nat
  reductionOfDeductibleCosts : Nat
  noOtherLocalBenefit : Bool
  deriving Repr, ToJson, DecidableEq

def grant (n : Nat) (duration : Option Nat) (addback := 0) (exclusive := false) :=
  Allowed.mk n duration addback exclusive

inductive Food where
  | produce | meat | poultry | eggs | fish | rice | beans | processedProduceOrPureJuice
  | dairy | formula | vegetableOrOliveOil | soupSauceSalsa | breadPasta | cannedMeatSeafood | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Wholesale where
  units : Nat
  totalReceiptsCents : Nat
  deriving Repr, ToJson, FromJson

structure Gift where
  item : Food
  foodBankHere : Bool
  titleConforms : Bool
  plantManageHarvest : Bool
  otherwiseGrowsRaisesHarvestsPacksProcesses : Bool
  retailer : Bool
  completeCertificateOnRequest : Bool
  timelyOriginal : Bool
  similarSales : List Wholesale
  usdaSameGradeNearbyCents : Option Nat
  declaredUnits : Nat
  alsoQualifiedTransport : Bool
  ownDeliveryExpense : Nat
  eligibilityAndValuationSourceReviewed : Bool
  deriving Repr, ToJson, FromJson

def delivery (expense : Nat) :=
  let allowed := (expense+1)/2
  grant allowed none allowed

def foodEligible (x : Gift) :=
  x.eligibilityAndValuationSourceReviewed && x.completeCertificateOnRequest &&
    x.foodBankHere && x.titleConforms && x.item != .other && x.timelyOriginal &&
    (x.plantManageHarvest || (x.otherwiseGrowsRaisesHarvestsPacksProcesses && !x.retailer))

def wholesale (x : Gift) : Option (Nat × Nat) :=
  if x.similarSales.isEmpty then x.usdaSameGradeNearbyCents.map (fun n => (n*x.declaredUnits,1))
  else if x.similarSales.any (fun v => v.units == 0) then none
  else some (x.declaredUnits*(x.similarSales.map Wholesale.totalReceiptsCents).sum,
    (x.similarSales.map Wholesale.units).sum)

def fruitCredit (x : Gift) : Option Allowed := do
  if !foodEligible x then return grant 0 (some 7)
  let (v,count) ← wholesale x
  let n := DRD.ratio 15 (10000*count) v
  return grant n (some 7) n

def agriculturalTransport : Article "CA:17053.12" :=
  ⟨direct (fun s : Gift => s.alsoQualifiedTransport && s.completeCertificateOnRequest) (fun x => delivery x.ownDeliveryExpense)⟩
def sharedCarrier : Article "CA:23608" := ⟨agriculturalTransport.rule⟩
def foodDonors : Article "CA:17053.88.5" := ⟨direct foodEligible fruitCredit⟩
def farmDonations : Article "CA:23688.5" := ⟨foodDonors.rule⟩

structure Produce where
  wholesaleDollars : Option Nat
  product : Allowed
  shipment : Allowed
  deriving DecidableEq, Repr, ToJson

def donated (q : Gift) : Except String Produce := do
  if !q.eligibilityAndValuationSourceReviewed || !q.completeCertificateOnRequest then
    throw "Review agricultural classes, credit dates, delivery documentation and monthly wholesale records"
  let some item := fruitCredit q | throw "Missing same-grade wholesale records or USDA value"
  let v := if foodEligible q then (wholesale q).map (fun p => DRD.ratio 1 (100*p.2) p.1) else none
  return ⟨v,item,delivery (if q.alsoQualifiedTransport then q.ownDeliveryExpense else 0)⟩

def foodExample (sales : Bool) (retail := false) : Gift :=
  ⟨.processedProduceOrPureJuice,true,true,false,true,retail,true,true,
    if sales then [⟨500,40000⟩,⟨100,20000⟩] else [],some 150,10000,true,900,true⟩

theorem own_sales_first (x : Gift) (s : !x.similarSales.isEmpty) (price : Option Nat) :
    wholesale {x with usdaSameGradeNearbyCents := price} = wholesale x := by
  simp_all [wholesale]

def heritageOpen (n : Nat) :=
  (20000101 ≤ n && n ≤ 20080630) || (20100101 ≤ n && n ≤ 20200630) ||
    (20210101 ≤ n && n ≤ 20260630)
structure Nature where
  transferred : Date
  boardApprovedAuthorizedRecipientAndDivision28 : Bool
  value : Nat
  interestOnTransferBP : Nat
def heritage (d : Nature) :=
  grant (DRD.ratio (55*d.interestOnTransferBP) 1000000 d.value)
    (some (if d.transferred.year < 2015 then 8 else 15)) 0 true

def natureDonation : Article "CA:17053.30" :=
  ⟨direct (fun s => s.transferred.valid && heritageOpen s.transferred.stamp &&
    s.interestOnTransferBP ≤ 10000 && s.boardApprovedAuthorizedRecipientAndDivision28) heritage⟩
def heritageAgent : Article "CA:23630" := ⟨natureDonation.rule⟩

structure College where
  year : Nat
  paidWithApproval : Nat
  remainingGroupedAllocation : Nat
  authorityCertified : Bool
  deriving Repr, ToJson, FromJson

def allocated (q : College) :=
  let full := (q.paidWithApproval+1)/2
  q.year ≥ 2017 && q.year ≤ 2027 && q.authorityCertified &&
    full ≤ q.remainingGroupedAllocation && q.remainingGroupedAllocation ≤ 500000000

def half (q : College) := grant ((q.paidWithApproval+1)/2) (some 6) q.paidWithApproval true
def collegeFund : Article "CA:17053.87" := ⟨direct allocated half⟩
def matchingFund : Article "CA:23687" := ⟨collegeFund.rule⟩

def creditReduction (paid expectedLocal : Nat) :=
  if 100*expectedLocal ≤ 15*paid then 0 else min paid expectedLocal

theorem exact_fifteen (gift expected : Nat) (h : 100*expected = 15*gift) :
    creditReduction gift expected = 0 := by simp [creditReduction,h]

structure CollegeDonor where
  contribution : College
  currentSafeHarbor : Bool
  propertyTaxOtherwisePaid : Nat
  wages : Nat
  cashQualifiedAndNoOtherIncomeOrTaxPaid : Bool
  deriving Repr, ToJson, FromJson

structure Joint where
  proposed : Nat
  creditUsed : Nat
  carry : Nat
  federalCharitableBase : Nat
  disallowedConvertedThisYear : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def capCharity (q : CollegeDonor) : Except String Joint := do
  let c := q.contribution
  if c.year != 2025 || !allocated c || !q.cashQualifiedAndNoOtherIncomeOrTaxPaid ||
     q.wages < 60000 || 2*c.paidWithApproval > q.wages || c.paidWithApproval > 5000000 then
    throw "Require qualified cash, original allocation, separate property taxes and no carry, other contributions, receipts or offsets"
  let credit := (half c).earned
  let denial := creditReduction c.paidWithApproval credit
  let gift := c.paidWithApproval-denial
  let run := fun salt : Nat =>
    let h := {California.Examples.worker with
      wages := q.wages, charitableCash := gift,
      stateLocalTaxes := q.propertyTaxOtherwisePaid+salt}
    let b := ResidencyFlow.blank h .resident
    let st := {b.base.california with
      items := {propertyPaid := q.propertyTaxOtherwisePaid, charityDifference := -(gift:Int)},
      claims := {businessB := credit}}
    let both := {b.base with california := st, federalItemize := none, californiaItemize := none}
    Personal.calculate {b with base := both}
  let preliminary ← run 0
  let used := preliminary.california.creditsUsed.belowTMT.toNat
  let extra := if q.currentSafeHarbor then min used denial else 0
  let r ← run extra
  if used > credit || r.california.creditsUsed.belowTMT != used ||
      preliminary.california.totalTax != r.california.totalTax then
    throw "Safe harbor needs a second review of actual state credit use and liability"
  return ⟨credit,used,credit-used,gift,extra,r⟩

def donor (apply : Bool) : CollegeDonor :=
  ⟨⟨2025,40000,1000000,true⟩,apply,8000,240000,true⟩

theorem distinct_horizons :
    heritageOpen 20260630 ∧ !heritageOpen 20260701 ∧
    (heritage ⟨⟨2025,1,1⟩,true,80000,5000⟩).earned = 22000 ∧
    (half (donor true).contribution).normalCarryYears = some 6 := by decide +kernel

end TaxLaw.Incentives
