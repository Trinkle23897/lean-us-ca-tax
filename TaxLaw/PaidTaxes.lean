import TaxLaw.IndividualRules

/-! Calendar-year cash-basis residents. Whole dollars. All amounts are
    substantiated personal tax principal, net of same-year reimbursements.
    Nonbusiness items only. Keep date of payment separate from return year. -/
namespace TaxLaw.SALT
open Lean TaxCode.Individual

inductive ArticleType where | food | clothing | medical | vehicle | general
  deriving Repr, ToJson, FromJson, DecidableEq

structure Purchase where
  kind : ArticleType
  broadRetailSingleRateOrCompensatingEquivalent : Bool
  imposedOnBuyerOrStatedAndPaidByConsumer : Bool
  paid : Nat
  atGeneralRate : Nat
  tableSupplementPermitted : Bool
  deriving Repr, ToJson, FromJson

def sales (p : Purchase) :=
  if !p.broadRetailSingleRateOrCompensatingEquivalent ||
     !p.imposedOnBuyerOrStatedAndPaidByConsumer then 0
  else if p.kind == .vehicle then min p.paid p.atGeneralRate
  else if p.paid == p.atGeneralRate || (p.paid < p.atGeneralRate && p.kind != .general)
    then p.paid else 0

theorem vehicle_ceiling (p : Purchase) (motor : p.kind = .vehicle) :
    sales p ≤ p.atGeneralRate ∧ sales p ≤ p.paid := by
  simp only [sales,motor,beq_self_eq_true,↓reduceIte]; split <;> omega

inductive Election where
  | income
  | receipts (entries : List Purchase)
  | tables (verifiedWorksheet : Nat) (additionalItems : List Purchase)
  | verifiedReceiptCents (allowable : Nat)
  deriving Repr, ToJson, FromJson

def chosen (income : Nat) : Election → Nat
  | .income => income
  | .verifiedReceiptCents n => (n+50)/100
  | .receipts xs => (xs.map sales).sum
  | .tables n xs => n + ((xs.filter (·.tableSupplementPermitted)).map sales).sum

theorem mutually_exclusive (a b n : Nat) (xs : List Purchase) :
    chosen a (.receipts xs) = chosen b (.receipts xs) ∧
    chosen a (.tables n xs) = chosen b (.tables n xs) := ⟨rfl,rfl⟩

structure Deposit where
  on : Date
  amount : Nat
  deriving Repr, ToJson, FromJson

def paid2025 (xs : List Deposit) := ((xs.filter (·.on.year == 2025)).map (·.amount)).sum

theorem january (xs : List Deposit) (x : Deposit) (late : x.on.year = 2026) :
    paid2025 (x::xs) = paid2025 xs := by simp [paid2025,late]

-- One sale in a uniform real property tax year. The closing day
-- belongs to the buyer. Amounts are allocated before rounding.
structure Transfer where
  first : Date
  last : Date
  sale : Date
  annual : Nat
  isSeller : Bool
  sellerLiableOrHeldWhenLienIfNeither : Bool
  paidOn : Option Date
  deriving Repr, ToJson, FromJson

def days (x : Transfer) := civilDay x.last + 1 - civilDay x.first
def earlier (x : Transfer) := civilDay x.sale - civilDay x.first
def sellerPart (x : Transfer) := min (earlier x) (days x) * x.annual
def buyerPart (x : Transfer) := days x * x.annual - sellerPart x
def numerator (x : Transfer) := if x.isSeller then sellerPart x else buyerPart x
def imputedPayment (x : Transfer) :=
  if x.isSeller != x.sellerLiableOrHeldWhenLienIfNeither then some x.sale else x.paidOn
def prorated (x : Transfer) := (2 * numerator x + days x) / (2 * days x)

theorem sale_day (x : Transfer) (h : x.sale = x.first) :
    sellerPart x = 0 ∧ buyerPart x = days x * x.annual := by
  simp [earlier,h,sellerPart,buyerPart]

theorem allocation_conserves (x : Transfer) :
    sellerPart x + buyerPart x = days x * x.annual := by
  have h : sellerPart x ≤ days x * x.annual :=
    Nat.mul_le_mul_right x.annual (Nat.min_le_right (earlier x) (days x))
  unfold buyerPart
  omega

-- 2025 Schedule 1 refund worksheet. Do not accept cases referred
-- to Pub. 525 as if they were automatically taxable or tax free.
structure Itemized2024 where
  filing : Filing
  ageOrBlindBoxes : Nat
  spouseItemizedOnSeparateReturn : Bool
  incomeTax5a : Nat
  property5bc : Nat
  salesAlternative : Nat
  totalItemized : Nat
  taxableBeforeZero : Int
  noWorksheetExceptions : Bool
  deriving Repr, ToJson, FromJson

def standard24 (x : Itemized2024) :=
  if x.spouseItemizedOnSeparateReturn then 0 else
  let base := match x.filing with
    | .mfj | .qss => 29200 | .hoh => 21900 | _ => 14600
  base + x.ageOrBlindBoxes * (if x.filing == .single || x.filing == .hoh then 1950 else 1550)

def overCap24 (x : Itemized2024) :=
  x.incomeTax5a + x.property5bc - (if x.filing == .mfs then 5000 else 10000)

inductive Deducted where
  | standard | sales | income (prior : Itemized2024)
  deriving Repr, ToJson, FromJson

structure Refund where
  /-- Include the part applied to the new return. -/
  total : Nat
  appliedTo2025 : Option Deposit
  deducted : Deducted
  deriving Repr, ToJson, FromJson

def recovered (x : Refund) : Nat :=
  match x.deducted with
  | .income p => min (x.total - overCap24 p) (p.totalItemized - standard24 p)
  | _ => 0

theorem no_tax_benefit (x : Refund) (s : Itemized2024) (e : x.deducted = .income s)
    (h : x.total ≤ overCap24 s ∨ s.totalItemized ≤ standard24 s) :
    recovered x = 0 := by simp only [recovered,e]; omega

theorem sales_refund_zero (x : Refund) : recovered {x with deducted := .sales} = 0 := rfl

def checkRefund (f : Filing) (x : Refund) : Except String Unit := do
  if x.appliedTo2025.any (fun p => !p.on.valid || p.on.year != 2025 || p.amount > x.total) then
    throw "Overpayment credit needs an established 2025 effective date and cannot exceed the refund"
  if let .income q := x.deducted then
    if !q.noWorksheetExceptions || q.taxableBeforeZero ≤ 0 ||
        q.ageOrBlindBoxes > (if q.filing == .mfj || q.filing == .mfs then 4 else 2) ||
        q.filing != f || (q.spouseItemizedOnSeparateReturn && f != .mfs) ||
        q.totalItemized < q.incomeTax5a+q.property5bc-overCap24 q ||
        x.total > q.incomeTax5a-q.salesAlternative then
      throw "2024 refund requires Pub. 525 or other benefit review. Check prior SALT, credits, AMT and filing status."

structure Ledger where
  verifiedCashPersonalAndOrdinaryDates : Bool
  caWithholding : Nat
  caEstimatesFor2025 : List Deposit
  mandatoryDisability : Nat
  otherEligibleIncomeTaxesPaid2025 : Nat
  refund2024 : Option Refund
  election : Election
  domesticRealOther : Nat
  annualAdValoremPersonal : Nat
  domesticTransfer : Option Transfer
  foreignReal : Nat
  deriving Repr, ToJson, FromJson

def estimates (x : Ledger) :=
  x.caEstimatesFor2025 ++ ((x.refund2024.bind (·.appliedTo2025)).toList)

structure Split where
  incomePaid : Nat
  chosenIncomeOrSales : Nat
  transferShare : Nat
  domesticProperty : Nat
  foreignReal : Nat
  federalBeforeCap : Nat
  stateBeforeLimit : Nat
  refundInIncome : Nat
  deriving Repr, DecidableEq, ToJson

def split (x : Ledger) : Split :=
  let income := x.caWithholding + paid2025 (estimates x) + x.mandatoryDisability +
    x.otherEligibleIncomeTaxesPaid2025
  let use := chosen income x.election
  let transfer := (x.domesticTransfer.map prorated).getD 0
  let prop := transfer + x.domesticRealOther + x.annualAdValoremPersonal
  ⟨income,use,transfer,prop,x.foreignReal,prop+use,prop+x.foreignReal,
    (x.refund2024.map recovered).getD 0⟩

theorem property_separate (x : Ledger) (y : Nat) (e : Election) :
    (split {x with foreignReal := y}).federalBeforeCap = (split x).federalBeforeCap ∧
    (split {x with election := e}).stateBeforeLimit = (split x).stateBeforeLimit ∧
    (split x).stateBeforeLimit ≤ (split x).federalBeforeCap + x.foreignReal := by
  refine ⟨rfl,rfl,?_⟩
  unfold split; dsimp only; omega

def validate (h : Household) (c : California.Facts) (x : Ledger) : Except String Split := do
  if !x.verifiedCashPersonalAndOrdinaryDates || c.residence.source?.isSome ||
      h.stateLocalTaxes != 0 || c.items.propertyPaid != 0 then
    throw "Use the personal tax ledger once for calendar-year cash-basis residents with ordinary payment dates"
  if x.caEstimatesFor2025.any (fun p => !p.on.valid || p.on.year < 2025 || p.on.year > 2026) then
    throw "Check dates and return year of actual payments"
  if let some p := x.domesticTransfer then
    if !p.first.valid || !p.last.valid || !p.sale.valid || p.sale.year != 2025 ||
        p.sale.stamp < p.first.stamp || p.last.stamp < p.sale.stamp ||
        days p == 0 || days p > 366 || p.paidOn.any (fun d => !d.valid) ||
        !(imputedPayment p).any (fun d => d.year == 2025) then
      throw "One uniform property-tax period with sale and actual or deemed payment in 2025 is required"
  if let some r := x.refund2024 then checkRefund h.filing r
  if let .tables _ xs := x.election then
    if !xs.all (·.tableSupplementPermitted) then throw "Do not add ordinary purchases to optional sales-tax tables"
  return split x

end TaxLaw.SALT
