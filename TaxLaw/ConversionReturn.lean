import TaxLaw.BuiltIn

namespace TaxLaw.SmallFirm
open Lean SourceReading
open California (Date)
open California.Enterprise (Passive SCorporation)

/-- One investment asset owned before conversion sold in 2025, sole
    full-year resident owner. No AE&P, operating profit, other limits,
    carryovers, §593 item, QSubs or ordinary entity taxes deductible
    federally this year. Gross-to-net K-1 losses retain LTCG character. -/
structure InvestmentSale where
  convertedJanuary : Nat
  sold : Date
  marketAtConversion : Nat
  usCost : Nat
  caCost : Nat
  saleNet : Nat
  wages : Nat
  eligibilityPeriodAssetEPAndPaymentTimingConfirmed : Bool
  deriving Repr, ToJson, FromJson

def single (x : InvestmentSale) (cost : Nat) : Limit :=
  let available := x.marketAtConversion-cost
  let realized := x.saleNet-cost
  ⟨⟨x.convertedJanuary,1,1⟩,x.sold,false,true,available,min available realized,0,realized,0,0⟩

structure Combined where
  us : Special
  state : Special
  californiaOrdinary : Nat
  shareholderUSGain : Nat
  shareholderCAGain : Nat
  entityPlusShareholder : Int
  owner : Personal.Output
  deriving Repr, ToJson

def disposition (x : InvestmentSale) : Except String Combined := do
  if !x.eligibilityPeriodAssetEPAndPaymentTimingConfirmed ||
     !x.sold.valid2025 || x.convertedJanuary < 2003 || x.convertedJanuary > 2025 ||
     x.saleNet < max x.usCost x.caCost || x.wages < 60000 then
    throw "Check S conversion, cash payments, basis, no special liabilities, sole resident shareholder"
  let f := gains false false (single x x.usCost)
  let s := gains true false (single x x.caCost)
  let us := x.saleNet-x.usCost-f.imposed
  let ca := x.saleNet-x.caCost-s.imposed
  let body : SCorporation := {status := .franchise, financial := false,
                               incomeBeforeSpecialDeduction := (x.saleNet-x.caCost : Nat)}
  let zero : Passive := ⟨false,0,0,0,0⟩
  let state := (localBill ⟨body,single x x.caCost,⟨zero,zero,false,false,false⟩⟩).toNat
  let owner ← Personal.calculate (Payout.ordinaryOwner x.wages true us ((ca:Int)-us))
  return ⟨f,s,state-s.imposed,us,ca,(f.imposed+state:Nat)+owner.netTax,owner⟩

def conversion (year : Nat) : InvestmentSale :=
  ⟨year,⟨2025,5,2⟩,300000,120000,120000,350000,120000,true⟩

theorem different_windows :
    let x := single (conversion 2020) 120000
    (gains true false x).imposed = 15912 ∧ (gains false false x).imposed = 0 ∧
      (gains true false (single (conversion 2015) 120000)).imposed = 0 := by decide +kernel

structure PassiveYear where
  income : Investment
  separateFederal1362Gross : Nat
  separateFederal1362Passive : Nat
  priorTwoExcessYears : Bool
  eligibleConditionAndIncomeChecked : Bool
  deriving Repr, ToJson, FromJson

structure Finish where
  usExcessTaxBase : Nat
  usTax : Nat
  stateExcessTaxBase : Nat
  stateTax : Nat
  appliesNextYearTermination : Bool
  deriving DecidableEq, Repr, ToJson

def passives (x : PassiveYear) : Except String Finish := do
  let p := x.income
  if !x.eligibleConditionAndIncomeChecked ||
     [p.us,p.state].any (fun w => w.passive > w.gross) ||
      x.separateFederal1362Passive > x.separateFederal1362Gross then
    throw "Check AE&P and gross receipts under each separate provision"
  let u := passiveBill false p
  let s := passiveBill true p
  let ends := terminatesAfterYear x.priorTwoExcessYears p.us.hasAccumulatedEP
    x.separateFederal1362Gross x.separateFederal1362Passive
  return ⟨u.2.1,u.2.2,s.2.1,s.2.2,ends⟩

def watch (n : Nat) (income := 100000) : PassiveYear :=
  let us := Passive.mk true 400000 n 20000 income
  let state := {us with gross := 300000,passive := 100000,taxableLimit := 80000}
  ⟨⟨us,state,false,false,false⟩,400000,n,true,true⟩

theorem loss_does_not_save_election :
    (passives (watch 125000 0)).toOption = some ⟨0,0,0,0,true⟩ ∧
    (passives (watch 100000)).toOption = some ⟨0,0,0,0,false⟩ := by decide +kernel

end TaxLaw.SmallFirm
