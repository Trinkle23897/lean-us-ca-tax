import TaxLaw.OverseasEmployeeTaxes

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open TaxCode.Individual
open TaxCode.Forms.ScheduleD (Inputs)
def stacked2555 (x : EarnedAbroad) : Option Nat := do
  let p ← x.stacking
  let r ← overseasAmounts x
  -- Form 1040 instruction worksheet, lines 2a through 2c.
  return r.netExcluded+r.currentDeducted+r.pastDeducted-p.itemizedOrOtherDisallowances
def worksheet2555 (x : EarnedAbroad) : List Finding :=
  let e := stacked2555 x
  let p := x.stacking.getD ⟨MinimumLaw.onlyGain 0 0,MinimumLaw.onlyGain 0 0,0,0⟩
  let r := p.regular
  let a := p.alternative
  let ordinaryBands := fun (v : Inputs) => v.r28 == 0 && v.u1250 == 0 && v.ncg0 ≥ 0 && v.qd ≥ 0
  let sameReturn := e.isSome && r.filing == a.filing && ordinaryBands r && ordinaryBands a && r.ti ≥ 0
  let excluded := e.getD 0
  let regular := sameReturn && r.ti > 0 && excluded > 0
  let taxable := C.taxableExcessQ r.filing p.amti
  let alternative := sameReturn && taxable > 0 && excluded > 0
  let adjusted := Foreign.stacked excluded r
  let loss := (r.ncg0+r.qd-r.ti).toNat
  let amtLoss := (16*(a.ncg0+a.qd)-taxable).toNat
  let t := Foreign.tentative excluded taxable r a
  [optionalAmount e ++ reviewIf (!sameReturn) "Check both worksheets, special capital rates and amounts under §911(d)(6).",
   balanceIf regular (Foreign.regular excluded r),
   balanceIf regular (Capital.regular adjusted),
   balanceIf regular (C.line16Tax r.filing excluded),
   balanceIf alternative t,
   shareIf alternative (taxable.toNat + 16*excluded) 16,
   shareIf alternative (C.rate2628 r.filing (16*(excluded:Int))).toNat 1600,
   amountIf sameReturn (p.itemizedOrOtherDisallowances+x.expensesAttributable44),
   amountIf regular loss,
   balanceIf regular adjusted.ncg0,
   balanceIf regular adjusted.qd,
   instructionIf (loss > 0) "Add the capital gain excess to §1(h)(4)(B) losses before determining adjusted and special-rate gains.",
   shareIf alternative amtLoss 16,
   shareIf alternative (min taxable.toNat (16*(a.ncg0+a.qd).toNat)) 16,
   instructionIf alternative "Use the stacked regular computation for the two preferential-rate thresholds.",
   instructionIf true "Use §1(h) gain definitions.",
   instructionIf true "Apply §§6001, 6011 and 6012(c)."]

inductive CivilianPayment where
  | foreignService | intelligence | overseasAllowances | administrativeExpenses
  | outerCOLA | volunteer | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CivilianAssistance where
  receipt : CivilianPayment
  amount : Nat
  properEmployeeOrFamilyAndStatutoryAuthority : Bool
  postDifferential : Bool := false
  stationedOutsideContinentalExceptAlaska : Bool := false
  approvedCOLAOutsideTitleII : Bool := false
  termination : Nat := 0
  leave : Nat := 0
  domesticLeaderTrainingFamily : Nat := 0
  designatedBasicCompensation : Nat := 0
  deriving Repr, ToJson, FromJson
def federalForeignAuthority (x : CivilianAssistance) :=
  x.receipt matches .foreignService | .intelligence | .overseasAllowances | .administrativeExpenses
def serviceAllowances (x : CivilianAssistance) : Option Nat := do
  guard x.properEmployeeOrFamilyAndStatutoryAuthority
  match x.receipt with
  | .volunteer =>
    let excludedFromRelief := x.termination+x.leave+x.domesticLeaderTrainingFamily+x.designatedBasicCompensation
    guard (excludedFromRelief ≤ x.amount)
    return x.amount-excludedFromRelief
  | .outerCOLA =>
    let eligible := x.stationedOutsideContinentalExceptAlaska && x.approvedCOLAOutsideTitleII
    return if International.allowanceExcluded (.outerUSNotAlaskaCOLA eligible) then x.amount else 0
  | _ =>
    return if International.allowanceExcluded (.civilianForeignArea (federalForeignAuthority x) x.postDifferential)
           then x.amount else 0
def allowance912Rows (x : CivilianAssistance) : List Finding :=
  let q := serviceAllowances x
  let amt := fun t => amountIf (q.isSome && x.receipt == t) (q.getD 0)
  let excluded := amountIf (q.isSome && x.receipt == .volunteer)
  [optionalAmount q ++ reviewIf q.isNone "Reconcile allowances and verify the statutory authority.",
   amountIf (q.isSome && federalForeignAuthority x) (q.getD 0),
   amt .foreignService,amt .intelligence,amt .overseasAllowances,amt .administrativeExpenses,
   amt .outerCOLA,amt .volunteer,excluded x.termination,excluded x.leave,excluded x.domesticLeaderTrainingFamily,
   excluded x.designatedBasicCompensation]
def volunteerPay : CivilianAssistance :=
  {receipt := .volunteer,amount := 27500,properEmployeeOrFamilyAndStatutoryAuthority := true,
   leave := 1500,designatedBasicCompensation := 6000}
theorem peace_corps_payments_separated :
    serviceAllowances volunteerPay = some 20000 ∧
    serviceAllowances {receipt := .foreignService,amount := 7000,postDifferential := true,
                        properEmployeeOrFamilyAndStatutoryAuthority := true} = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
