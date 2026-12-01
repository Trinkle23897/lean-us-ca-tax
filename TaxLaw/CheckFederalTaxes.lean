import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSalesElection

namespace TaxLaw.CheckFederalTaxes
open Lean StatutoryCheck

open California (Date)
open CheckFederalLevies CheckFederalSalesElection

/-- Only the transfer tax allocable to the transfer included in gross
    income enters the computation. Timely payments are dated at the
    end of the transfer year of the distributee or terminating trust. -/
structure GST where
  federal2601Cents : Nat
  formerState2604Cents : Nat
  onGrossIncomePortionCents : Nat
  accumulationDistribution666 : Bool
  paymentOrAccrualYear : Nat
  transferYear : Nat
  transferYearEnd : Date
  paymentDate : Option Date
  extendedTransferReturnDue : Date
  deriving Repr, ToJson, FromJson

def GST.valid (x : GST) :=
  x.onGrossIncomePortionCents ≤ x.federal2601Cents+x.formerState2604Cents &&
    x.transferYearEnd.valid && x.transferYear ≤ x.transferYearEnd.year &&
    x.transferYearEnd.year ≤ x.transferYear+1 && x.extendedTransferReturnDue.valid &&
    x.extendedTransferReturnDue.year ≥ x.transferYear &&
    x.paymentDate.all (fun d => d.valid && d.year ≥ x.transferYear)

def deemedPayment (x : GST) :=
  if !x.accumulationDistribution666 && x.onGrossIncomePortionCents > 0 &&
    x.paymentDate.any (fun d => d.stamp ≤ x.extendedTransferReturnDue.stamp)
  then some x.transferYearEnd else none

def gst (x : GST) :=
  let y := if (deemedPayment x).isSome then x.transferYear else x.paymentOrAccrualYear
  if !x.accumulationDistribution666 && y == 2025 then x.onGrossIncomePortionCents else 0

def transferDeduction (x : GST) :=
  let actual := if x.paymentOrAccrualYear = 2025 then x.onGrossIncomePortionCents else 0
  if x.accumulationDistribution666 then 0 else
  match x.paymentDate with
  | none => actual
  | some d =>
    if d.stamp > x.extendedTransferReturnDue.stamp then actual
    else if x.transferYear = 2025 then x.onGrossIncomePortionCents else 0

theorem gst_exact (x : GST) : gst x = transferDeduction x := by
  cases e : x.paymentDate <;> simp [gst,transferDeduction,deemedPayment,e] <;> grind

structure Year where
  payor : Payor
  agiDollars : Int
  excluded911Cents : Nat
  excluded931Cents : Nat
  excluded933Cents : Nat
  anyForeignTaxCredit901 : Bool
  method : Method
  spouseMethod : Option OptionalSales.Election
  levies : List Tax
  distributions : List GST := []
  total1401Cents : Nat := 0
  additional1401b2Cents : Nat := 0
  deriving Repr, ToJson, FromJson

def taxValid (x : Tax) :=
  let amount := x.amountCents
  let other := match x.assessed with | .real held => held | _ => 0
  other ≤ amount && x.interestAndMaintenanceOnImprovementCents.all (· ≤ amount - other)

def Year.valid (x : Year) :=
  x.levies.all taxValid && x.distributions.all GST.valid &&
    x.additional1401b2Cents ≤ x.total1401Cents &&
    (x.total1401Cents == 0 || match x.payor with | .person _ => true | _ => false)

def modified (x : Year) :=
  x.agiDollars*100+x.excluded911Cents+x.excluded931Cents+x.excluded933Cents

structure Deductions where
  eligibleSalesCents : Nat
  beforeCapCents : Nat
  capTwentiethsOfCent : Option Nat
  afterCapTwentiethsOfCent : Nat
  outsideCapCents : Nat
  gstDeemedPaymentDays : List (Option Date)
  gstCents : Nat
  nonemployeeBusiness164fHalfCents : Nat
  totalDeductibleTwentiethsOfCent : Nat
  acquisitionCostCents : Nat
  reductionOfAmountRealizedCents : Nat
  deriving Repr, ToJson, DecidableEq

def annual (x : Year) (sales : Nat) : Deductions :=
  let subtotal := fun d => subtotal x.payor (replacing x.method) x.anyForeignTaxCredit901 d x.levies
  let limit := if personalLimit x.payor then some (cap (separate x.payor) (modified x)) else none
  let before := subtotal .subjectTo164Limit + if limit.isSome then sales else 0
  let remainder := subtotal .current + if limit.isSome then 0 else sales
  let taxable := min (20*before) (limit.getD (20*before))
  let payroll := 2*x.total1401Cents -
    CheckFederalTaxBars.deniedHalfCents ⟨.selfEmployment1401 x.additional1401b2Cents,x.total1401Cents⟩
  let distributed := (x.distributions.map gst).sum
  ⟨sales,before,limit,taxable,remainder,x.distributions.map deemedPayment,distributed,payroll,
   taxable+20*(remainder+distributed)+10*payroll,subtotal .propertyCost,subtotal .reduceAmountRealized⟩

def statutoryAmounts (x : Year) (sales : Nat) : Deductions :=
  let classified := fun d => statuteSubtotal x.payor (replacing x.method) x.anyForeignTaxCredit901 d x.levies
  let capped := personalLimit x.payor
  let eligible := if capped then sales+classified .subjectTo164Limit else classified .subjectTo164Limit
  let ordinary := if capped then classified .current else sales+classified .current
  let ceiling := statutoryCap (separate x.payor) (modified x)
  let limited := if capped && eligible*20 > ceiling then ceiling else eligible*20
  let business := x.total1401Cents - x.additional1401b2Cents
  let distributions := (x.distributions.map transferDeduction).sum
  ⟨sales,eligible,if capped then some ceiling else none,limited,ordinary,x.distributions.map deemedPayment,
   distributions,business,20*distributions+10*business+20*ordinary+limited,classified .propertyCost,
   classified .reduceAmountRealized⟩

theorem annual_exact (x : Year) (n : Nat) : annual x n = statutoryAmounts x n := by
  have h := funext gst_exact
  simp only [annual,statutoryAmounts,amounts_exact,ceiling_exact,h, CheckFederalTaxBars.deniedHalfCents,SALT.denied]
  cases personalLimit x.payor <;> simp <;> (try split) <;> omega

inductive Liability where
  | seller | buyer | neither (sellerHeldWhenLienAttached : Bool)
  deriving Repr, ToJson, FromJson

def sellerLiable : Liability → Bool
  | .seller => true
  | .buyer => false
  | .neither holder => holder

/-- §164(d) deals in portions of a real property tax year. Supply
    uniform periods separately and aggregate before rounding. -/
structure Sale where
  first : Date
  last : Date
  closing : Date
  taxCents : Nat
  forSeller : Bool
  liability : Liability
  accrual : Bool
  election461c : Bool
  otherwiseNotAccruableCents : Nat
  deriving Repr, ToJson, FromJson

def Sale.valid (x : Sale) :=
  x.first.valid && x.last.valid && x.closing.valid &&
    x.first.stamp ≤ x.closing.stamp && x.closing.stamp ≤ x.last.stamp &&
    civilDay x.first ≤ civilDay x.closing && civilDay x.closing ≤ civilDay x.last

structure Proration where
  saleDay : Date
  denominator : Nat
  sellerCentsTimesDen : Nat
  buyerCentsTimesDen : Nat
  otherParty275CentsTimesDen : Nat
  deemedPaidAtSaleTimesDen : Nat
  deemedAccruedAtSaleTimesDen : Nat
  deriving Repr, ToJson, DecidableEq

def prorate (x : Sale) : Proration :=
  let t : SALT.Transfer := ⟨x.first,x.last,x.closing,x.taxCents,x.forSeller,sellerLiable x.liability,none⟩
  let part := SALT.numerator t
  let denom := SALT.days t
  let cash := if !x.accrual && x.forSeller != sellerLiable x.liability then part else 0
  let accrued := SALT.deemedAccrual part x.accrual x.election461c (x.otherwiseNotAccruableCents*denom)
  ⟨x.closing,denom,SALT.sellerPart t,SALT.buyerPart t,x.taxCents*denom-part,cash,accrued⟩

def allocation (x : Sale) : Proration :=
  let before := civilDay x.closing - civilDay x.first
  let fromSale := civilDay x.last + 1 - civilDay x.closing
  let seller := before*x.taxCents
  let buyer := fromSale*x.taxCents
  let own := if x.forSeller then seller else buyer
  let cash := if x.accrual || x.forSeller == sellerLiable x.liability then 0 else own
  let due := if !x.accrual || x.election461c then 0
    else min (x.otherwiseNotAccruableCents*(before+fromSale)) own
  ⟨x.closing,before+fromSale,seller,buyer,if x.forSeller then buyer else seller,cash,due⟩

theorem title_split (x : Sale) (ok : x.valid = true) : prorate x = allocation x := by
  have days : civilDay x.last + 1 - civilDay x.first =
      civilDay x.closing - civilDay x.first + (civilDay x.last + 1 - civilDay x.closing) := by
    simp only [Sale.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    omega
  have small (n m : Nat) : min n (n+m) = n := by omega
  simp only [prorate,allocation,SALT.numerator,SALT.buyerPart,SALT.sellerPart,SALT.days,SALT.earlier,
    SALT.deemedAccrual,days,small,Nat.add_mul,Nat.mul_add,Nat.add_sub_cancel_left,Proration.mk.injEq]
  cases x.forSeller <;> cases x.accrual <;> cases x.election461c <;> cases sellerLiable x.liability <;>
    simp [Nat.mul_comm,Nat.min_comm]

inductive Question where
  | deduction (year : Year)
  | propertySale (sale : Sale)
  deriving Repr, ToJson, FromJson

inductive Result where
  | deductions (y : Deductions)
  | propertyTax (x : Proration)
  deriving Repr, ToJson, DecidableEq

def taxFacts := "Reconcile levies, transfer-tax periods, and section 1401 tax components"
def saleFacts := "Property tax period including the closing date"
def electionFacts := "Personal charges, separate-spouse elections, or 2025 optional table and district data"

def run : Question → Outcome Result
  | .propertySale x => if x.valid then .special (.propertyTax (prorate x)) else .needs saleFacts
  | .deduction x => if !x.valid then .needs taxFacts else
    match salesCents x.payor x.agiDollars x.spouseMethod x.method with
    | some n => .ordinary (.deductions (annual x n))
    | none => .needs electionFacts

def law (q : Question) (v : Outcome Result) : Prop :=
  match q with
  | .propertySale x =>
    (x.valid = false ∧ v = .needs saleFacts) ∨ (x.valid = true ∧ v = .special (.propertyTax (allocation x)))
  | .deduction x =>
    (x.valid = false ∧ v = .needs taxFacts) ∨ (x.valid = true ∧
      match ruleSales x.payor x.agiDollars x.spouseMethod x.method with
      | none => v = .needs electionFacts
      | some n => v = .ordinary (.deductions (statutoryAmounts x n)))

theorem agrees (q : Question) (v : Outcome Result) : run q = v ↔ law q v := by
  cases q with
  | propertySale p => cases h : p.valid <;> simp [run,law,h,title_split,eq_comm]
  | deduction x =>
    simp only [run,law,election_exact,annual_exact]
    cases x.valid <;> cases ruleSales x.payor x.agiDollars x.spouseMethod x.method <;> simp [eq_comm]

def separateYear : Year :=
  {payor := .person .mfs, agiDollars := 270000, excluded911Cents := 0,
   excluded931Cents := 0, excluded933Cents := 0, anyForeignTaxCredit901 := true,
   method := .income, spouseMethod := none,
   levies := [⟨.stateLocalDC,.income 2025,2025,4200000,false,none,none,.own⟩,
     ⟨.foreign,.income 2025,2025,380000,false,none,none,.own⟩,
     ⟨.foreign,.real 0,2025,50000,true,none,none,.own⟩],
   total1401Cents := 200000, additional1401b2Cents := 10000}

theorem credit_real_estate_and_payroll :
    (annual separateYear 0).afterCapTwentiethsOfCent = 1700000*20 ∧
    (annual separateYear 0).outsideCapCents = 50000 ∧
    (annual {separateYear with anyForeignTaxCredit901 := false} 0).outsideCapCents = 430000 ∧
    (annual separateYear 0).nonemployeeBusiness164fHalfCents = 190000 := by decide +kernel

def taxes : Rule := rule law run agrees (.deduction separateYear)

end TaxLaw.CheckFederalTaxes
