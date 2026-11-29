import TaxLaw.ForeignHome
namespace TaxLaw.International
open Lean SourceReading Markets

inductive Levy where
  | admissibleIncomeWarOrExcessProfits
  | qualifiedInLieuOfGenerallyImposed
  | nonIncomeOrRefundableOrNoncompulsory
  deriving DecidableEq, Repr, ToJson, FromJson
def inLieu : Article "US:903" :=
  ⟨direct (fun x : Levy => x == .qualifiedInLieuOfGenerallyImposed) (fun _ => [901,164,275])⟩
structure WithholdingTest where
  /-- Days in 31-day or 91-day window, counted after risk reduction. -/
  daysWithinWindow : Nat
  preferredDividendOver366 : Bool
  diminishedRelatedPaymentTaxes : Nat
  statutoryHoldingPeriodException : Bool
  deemedPaidChainFails : Bool
  deriving Repr, ToJson, FromJson
def eligibleHold (x : WithholdingTest) :=
  (x.statutoryHoldingPeriodException ||
   x.daysWithinWindow > (if x.preferredDividendOver366 then 45 else 15)) && !x.deemedPaidChainFails
def taxesAfterHold (taxes : Nat) (v : WithholdingTest) :=
  if eligibleHold v then taxes-v.diminishedRelatedPaymentTaxes else 0
theorem sixteen_or_fortysix (v : WithholdingTest) (ex : v.statutoryHoldingPeriodException = false)
    (chain : v.deemedPaidChainFails = false) :
    eligibleHold v ↔ v.daysWithinWindow ≥ (if v.preferredDividendOver366 then 46 else 16) := by
  cases h : v.preferredDividendOver366 <;> simp [eligibleHold,h,ex,chain] <;> omega
structure Potential901 where
  eligibleTaxpayerTakesCredit : Bool
  nature : Levy
  prohibitedCountryNoOverride : Bool
  amount : Nat
  concessionSubsidyOrOtherDisallowed : Nat
  coveredAcquisitionDisqualified : Nat
  investmentHoldingTest : Option WithholdingTest
  deriving Repr, ToJson, FromJson
def otherwiseCreditable (p : Potential901) :=
  if p.nature == .nonIncomeOrRefundableOrNoncompulsory || p.prohibitedCountryNoOverride then 0
  else
    let n := p.amount-p.concessionSubsidyOrOtherDisallowed-p.coveredAcquisitionDisqualified
    match p.investmentHoldingTest with
    | none => n
    | some t => taxesAfterHold n t
def chooseCredit : Article "US:901" :=
  ⟨direct Potential901.eligibleTaxpayerTakesCredit otherwiseCreditable⟩

structure Accrual where
  totalsCountriesAndDetailsProved : Bool
  accrualAlreadyChosen : Bool
  electAccrualNow : Bool
  priorAccrual : Nat
  amountPaid : Nat
  paymentSettled : Bool
  unpaidAtTwoYearCutoff : Bool
  refunded : Nat
  subsequentlySettledAtPaymentDateFX : Bool
  deriving Repr, ToJson, FromJson
def accrualBasis (p : Accrual) := p.accrualAlreadyChosen || p.electAccrualNow
def recalculate (q : Accrual) :=
  q.refunded > 0 || (accrualBasis q && (q.unpaidAtTwoYearCutoff ||
    (q.paymentSettled && q.amountPaid != q.priorAccrual)))
def takeTax (q : Accrual) :=
  let paid := q.amountPaid-q.refunded
  if !q.totalsCountriesAndDetailsProved then 0
  else if !accrualBasis q || q.paymentSettled || q.unpaidAtTwoYearCutoff then paid
  else q.priorAccrual-q.refunded
def changeTax : Article "US:905" :=
  ⟨direct (fun _ => true) (fun x => (accrualBasis x,recalculate x,takeTax x,
       x.unpaidAtTwoYearCutoff && x.subsequentlySettledAtPaymentDateFX))⟩
theorem two_years_unpaid (q : Accrual) (c : q.unpaidAtTwoYearCutoff)
    (p : q.amountPaid = 0) : takeTax q = 0 := by simp [takeTax,c,p]

structure SplitTax where
  amountRelated : Nat
  specifiedSplitArrangement : Bool
  directOrIndirectUpOrDownShare : Fraction
  relation267or707orDesignated : Bool
  recognizedByCorrectParty : Bool
  deriving Repr, ToJson, FromJson
def linked (q : SplitTax) := q.relation267or707orDesignated ||
    (q.directOrIndirectUpOrDownShare.valid &&
       10*q.directOrIndirectUpOrDownShare.owned ≥ q.directOrIndirectUpOrDownShare.total)
def suspended (x : SplitTax) :=
  if x.specifiedSplitArrangement && linked x && !x.recognizedByCorrectParty then x.amountRelated else 0
def separatePayor : Article "US:909" :=
  ⟨direct (fun _ => true) (fun x => (suspended x,x.amountRelated-suspended x))⟩
theorem release_in_same_year (q : SplitTax) (h : q.recognizedByCorrectParty) :
    suspended q = 0 := by simp [suspended,h]
end TaxLaw.International
