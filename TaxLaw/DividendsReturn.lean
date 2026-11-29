import TaxLaw.DividendCalifornia
import TaxLaw.InterestReturn

/-! An ordinary unrelated distribution. Assume no §172(d)
    modifications except the DRD and exclude §250 in this return. -/
namespace TaxLaw.DRD
open Lean

structure Return where
  company : Corp.Corporation2025
  income : Domestic
  /-- One independent lot, no §25106, §24410, §24411, CAMT,
      §1059, special deductions, consolidated reporting, §172(d)
      adjustment, capital losses, allocation, basis or carry issue.
      The company profit does not yet include any of this dividend. -/
  ordinaryDividendAndAllRelevantLimitsConfirmed : Bool
  /-- Only for comparing the superseded text, including its own
      90/180-day test and payor earnings subject to California tax. -/
  hypotheticalCAAmountPassingAllPrintedTests : Option Nat
  deriving Repr, ToJson, FromJson

structure Result where
  eligible : Portion
  beforeSpecial : Int
  lossWaivesLimit : Bool
  allowedUS : Nat
  generatedLoss : Nat
  printedStateHypothetical : Option Nat
  allowedUnder24402 : Nat
  company : Corp.Both
  deriving Repr, ToJson

def ordinaryLimit (before : Int) (h : Domestic) (a : Portion) :=
  let loss := before < (a.available:Int)
  let isLarge := held h.voteAndValue 2000
  let part := limit ⟨before,if isLarge then h.dividend else 0,
    if isLarge then a.available else 0,if isLarge then 0 else a.available,0,decide loss⟩
  (decide loss,part.small+part.large)

theorem loss_exception (before : Int) (h : Domestic) (a : Portion) (l : before < a.available) :
    ordinaryLimit before h a = (true,a.available) := by
  cases c : held h.voteAndValue 2000 <;> simp [ordinaryLimit,limit,l,c]

def calculate (x : Return) : Except String Result := do
  let f := x.company
  let d := x.income
  let .allHere := f.state.apportionment | throw "Review business and nonbusiness sourcing"
  if !x.ordinaryDividendAndAllRelevantLimitsConfirmed || !screened d ||
      !d.subjectDomesticCorporation || !d.notExemptREITOrDisqualifiedDistribution ||
      !d.holding.exDividend.valid2025 || d.investmentCompanyRecipientSBIC ||
      d.qualifyingAffiliated243b || (x.hypotheticalCAAmountPassingAllPrintedTests.getD 0) > d.dividend ||
      f.state.solicitation.isSome || f.us.retained.isSome || f.us.erosion.benefits > 0 ||
      f.us.regularFTC > 0 || !f.us.losses.isEmpty || Corp.applicable f.us.group then
    throw "Review domestic distribution, tax status, periods and limitations"
  let withDividend := {f with operatingProfit := f.operatingProfit + d.dividend}
  let a := domestic d
  let before ← Corp.calculate withDividend
  let earnings := before.federal.beforeLoss
  let (exception,k) := ordinaryLimit earnings d a
  let ca := (ordinaryCA d.voteAndValue d.dividend).2
  let result ← Corp.calculate (Interest.deductCompany withDividend k ca)
  return ⟨a,earnings,exception,k,(-result.federal.beforeLoss).toNat,
    x.hypotheticalCAAmountPassingAllPrintedTests.map (printed24402 d.voteAndValue),ca,result⟩

def model (op : Int) (value : Nat := 2000) (last : Nat := 16) : Return :=
  let v := Stake.mk 2000 value
  let d : Domestic := ⟨true,true,false,false,v,⟨v,false,0,3000000,0⟩,
    ⟨⟨2025,1,1⟩,⟨2025,2,1⟩,⟨2025,2,last⟩,0,false⟩,100000,0⟩
  let f := {Cases.company with operatingProfit := op, stateDeduction := .paidOrAccrued 0}
  ⟨f,d,true,some (if last ≥ 16 then d.dividend else 0)⟩

def funded : Return :=
  let a := model 30000
  let financing := {a.income.financing with portfolioDebtAverage := 1500000, deductibleInterestAllocated := 14000}
  {a with income := {a.income with financing}}

set_option maxHeartbeats 4000000

theorem loss_542 :
    (calculate (model (-75000))).toOption.map (fun r => (r.lossWaivesLimit,r.allowedUS,r.generatedLoss)) =
    some (true,65000,40000) := by decide +kernel
theorem income_542 :
    (calculate (model (-30000))).toOption.map (fun r => (r.lossWaivesLimit,r.allowedUS,r.generatedLoss)) =
    some (false,45500,0) := by decide +kernel

end TaxLaw.DRD
