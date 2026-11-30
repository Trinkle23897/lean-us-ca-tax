import TaxLaw.FirstYearAnnualTax
namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open StateOwner (Form)
open California.Enterprise (llcFee llcEstimatePenalty)

def closedAnnualRows (f : Form) (x : MembersLaw.FinalRecord) : List EstimateLine :=
  let yes := MembersLaw.lastComplete f x
  let byExtension := x.submittedFinal.stamp ≤ x.lastAuthorizedFilingDay.stamp
  let last := x.precedingFinalDesignatedAndCorrectForm && byExtension && x.noLaterReturnToReflectThisTaxRequired
  [baseLine (MembersLaw.finalTax f x == some true) 0 ++
    missingEstimate (!yes) "Check the actual anniversary, postponed dates, prior return and SOS filing.",
   quarterDate (yes && last) x.submittedFinal,
   taxLine (yes && !x.didBusinessThereafter) "No later business in California.",
   quarterDate (yes && x.correctCertificateOrNotice && x.filedWithSOS.stamp < (MembersLaw.anniversary x).stamp) x.filedWithSOS,
   taxLine (yes && last) "Timely designated final annual return without a further return for this tax."]

def mailAfterClosingRows (x : MembersLaw.Mail) : List EstimateLine :=
  let ok := MembersLaw.validLetter x
  [quarterDate (ok && x.authorizedDecreeOrCertificateFiled.isSome)
     (x.authorizedDecreeOrCertificateFiled.getD x.received) ++
    missingEstimate (!ok) "Verify receipt and the actual filing date of the authorized instrument.",
   taxLine x.byMail "SOS recommends certified mail with return receipt. Announce acknowledgement within 21 days.",
   quarterDate ok (California.Statute.plusDays 21 x.received)]

-- Assume that gross income, goods costs and indirect distributions have
-- already been assigned under §§25135-7. The group allocation is only for
-- the one LLC assessed by FTB. Its members are jointly and severally liable.
structure LLCIncomeFee where
  year : PrivilegeYear
  gross24271 : Int
  goodsCost : Nat
  alreadyFeeBearingThroughAnotherLLC : Nat
  sourcedWithoutSalesFactorExclusions : Bool
  group : Option StateOwner.LLCGroup := none
  previousFee : Option Nat := none
  timelyPaid : Nat := 0
  deriving Repr,ToJson,FromJson

def singleIncome (x : LLCIncomeFee) :=
  (x.gross24271+x.goodsCost-x.alreadyFeeBearingThroughAnotherLLC).toNat
def feeIncome (x : LLCIncomeFee) :=
  singleIncome x + (x.group.map (fun c =>
    if StateOwner.combine c then c.additionalIncomeUnderElection else 0)).getD 0

structure FeeAccount where
  annual : Nat
  fullFee : Nat
  estimatedRequired : Bool
  balance : Nat
  penalty : Nat
  deriving Repr,DecidableEq

-- Review zero-tax cases with potentially chargeable income separately.
-- This avoids inferring whether an annual-tax exception also covers the fee.
def feeAccount (x : LLCIncomeFee) : Option FeeAccount := do
  let y := x.year
  let tax ← privilegeAmount .llc y
  let amount := llcFee (feeIncome x)
  if !(definedFirm .llc y && x.sourcedWithoutSalesFactorExclusions) ||
      y.record.yearStart.year < 2001 ||
      (tax == 0 && amount != 0) ||
      x.alreadyFeeBearingThroughAnotherLLC > (x.gross24271 + x.goodsCost).toNat ||
      (y.firstYear && x.previousFee.isSome) ||
      (!y.firstYear && x.previousFee.isNone && x.timelyPaid < amount) ||
      x.group.any (fun c => c.overlappingProfitsBP > 10000 || c.overlappingCapitalBP > 10000 ||
        c.ftbDeterminesThisIsTheSingleAggregate && !StateOwner.combine c) then none
  else
    let estimate := amount > 0 && (Returns.fifteenth y.record.yearStart 5).stamp ≤ y.yearEnd.stamp
    some ⟨tax,amount,estimate,amount-x.timelyPaid,
      (llcEstimatePenalty amount x.timelyPaid x.previousFee estimate).toNat⟩

def annualFeeRows (x : LLCIncomeFee) : List EstimateLine :=
  let y := x.year
  let ledger := feeAccount x
  let ok := ledger.isSome
  let a := ledger.getD ⟨0,0,false,0,0⟩
  let bill := fun n => baseLine (ok && a.fullFee == n) a.fullFee
  let merged := ok && x.group.any StateOwner.combine
  [baseLine ok a.fullFee ++ missingEstimate (!ok)
    "Check sourcing, previous fee, group assignment and whether annual-tax relief also affects the fee.",
   bill 900,bill 2500,bill 6000,bill 11790,
   baseLine ok (singleIncome x),
   taxLine x.sourcedWithoutSalesFactorExclusions "Apply §§25135–7 assignment without excluding receipts.",
   baseLine merged (feeIncome x) ++ taxLine merged "One assessment with joint and several group liability.",
   quarterDate (ok && a.fullFee > 0) y.record.nominalReturnDue ++ baseLine ok a.balance ++
     taxLine (ok && a.fullFee > 0) "Ordinary collection, refund, interest and penalty rules apply.",
   quarterDate (ok && a.estimatedRequired) (Returns.fifteenth y.record.yearStart 5),
   baseLine ok a.penalty ++ taxLine (ok && x.previousFee.any (· ≤ x.timelyPaid)) "Prior-fee safe harbor."]

def llcIncomeYear (y dollars paid : Nat) : LLCIncomeFee :=
  {year:=openingBusiness .llc y, gross24271:=dollars, goodsCost:=0,
   alreadyFeeBearingThroughAnotherLLC:=0, sourcedWithoutSalesFactorExclusions:=true,timelyPaid:=paid}

def firstAndFee (x : LLCIncomeFee) : Option Nat :=
  (feeAccount x).map (fun v => v.annual + v.fullFee + v.penalty)

theorem first_year_and_fee_steps :
    firstAndFee (llcIncomeYear 2026 250000 900) = some 1700 ∧
    firstAndFee (llcIncomeYear 2027 249999 0) = some 400 ∧
    firstAndFee (llcIncomeYear 2027 250000 900) = some 1300 ∧
    firstAndFee (llcIncomeYear 2027 250000 0) = some 1390 := by decide +kernel

theorem same_fee_safe (x : LLCIncomeFee) (v : FeeAccount) (prior : Nat)
    (h : feeAccount x = some v) (a : x.previousFee = some prior) (b : prior ≤ x.timelyPaid) :
    v.penalty = 0 := by
  unfold feeAccount at h
  cases z : privilegeAmount .llc x.year <;> simp [z] at h
  rw [←h.2]
  simp [llcEstimatePenalty,a,b]

end TaxLaw.IncomeDeductionsLaw
