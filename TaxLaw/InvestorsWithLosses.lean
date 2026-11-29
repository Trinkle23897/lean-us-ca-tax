import TaxLaw.OperatingDeduction
namespace TaxLaw.CarryLaw
open Lean
open Loss Capital Periods
/-- Retain a negative line 1. FTB 3805V Part II amounts other
    than taxable income are entered as positives. -/
structure ModifiedState where
 raw : Int
 capitalDeduction : Nat
 alreadyClaimedDisaster : Nat
 alreadyClaimedOperating : Nat
 changeToItemized : Nat
 deriving ToJson,FromJson,Repr
def capacityCA (x : ModifiedState) :=
 (x.raw+x.capitalDeduction+x.alreadyClaimedDisaster+x.alreadyClaimedOperating+x.changeToItemized).toNat
theorem add_then_floor (x : ModifiedState) (n : Nat) :
 some (capacityCA x)=some n ↔ (n:Int)=max 0
   (x.raw+x.capitalDeduction+x.alreadyClaimedDisaster+x.alreadyClaimedOperating+x.changeToItemized) := by
 simp only [capacityCA,Option.some.injEq];omega
/-- Single or joint US citizen, age 42, CA resident for the full year.
    Wages from one employer and net gains or losses on ordinary taxable
    shares. Identical character and basis on the four returns. Only one
    general federal vintage with no intervening modifications. Both AMT
    balances must be either zero or wholly absorbed, even under the
    stricter limits. No farm, dividend, disaster, passive or contract loss. -/
structure StocksAndNOL where
 joint : Bool
 wages : Nat
 market : Gains
 federal : Lot
 california : List Lot
 amtFederal : List Lot
 amtCalifornia : List Lot
 sameStocksInAllFourColumns : Bool
 householdAndCarryFactsConfirmed : Bool
 deriving Repr,ToJson,FromJson
def StocksAndNOL.filing (x : StocksAndNOL) : TaxCode.Individual.Filing :=
 if x.joint then .mfj else .single
def plusStocks (x : StocksAndNOL) (us ca a b : Nat) :=
 let p:PersonalYear:={zero with joint:=x.joint,spouseAge:=if x.joint then some 42 else none,
                                wagesOneEarner:=x.wages}
 let q:=simpleReturn p (-(us:Int)) (-(ca:Int)) (-(a:Int)) (-(b:Int))
 {q with base:={q.base with household:={q.base.household with
    shortTermGains:=x.market.short,longTermGains:=x.market.long}}}
def wageLimit (x : StocksAndNOL) :=
 x.sameStocksInAllFourColumns && x.householdAndCarryFactsConfirmed && 40000≤x.wages &&
 (x.wages+max 0 (x.market.short+x.market.long):Int)<200000 &&
 validLot false x.federal && validLedger true x.california &&
 validLedger false x.amtFederal && validLedger true x.amtCalifornia &&
 !x.california.any Lot.protectedCA && !x.amtCalifornia.any Lot.protectedCA
def claimF (x : StocksAndNOL) (before : Personal.Output) : Bases :=
 let raw:=before.federal.line.agi-before.federal.line.deduction
 let o:=old [x.federal]
 ⟨2025,.usual,raw,0,raw+(-x.market.taxed x.filing).toNat,o,x.federal.remaining-o,true⟩
def claimC (x : StocksAndNOL) (before : Personal.Output) : ModifiedState :=
 ⟨before.california.worldAGI-before.california.deduction,(-x.market.taxed x.filing).toNat,0,0,0⟩
def stockBooks (x : StocksAndNOL) (before : Personal.Output) (m : Limits) : Used :=
 let n:=m.modifiedIncomeForUse
 let a:=before.federal.audit.rawAMTI
 ⟨⟨(claimF x before).taxableBefore172And199AAnd250,m.claim,waterfall false false n n [x.federal]⟩,
    altUS a a x.amtFederal,residentCA (capacityCA (claimC x before)) false false x.california,
    residentCA before.california.worldAMTI true false x.amtCalifornia⟩
def paidAll (x : StocksAndNOL) (u : Used) :=
 u.alternative.canDeduct==balance x.amtFederal && u.stateAMT.canDeduct==balance x.amtCalifornia
def paidReturn (x : StocksAndNOL) (u : Used) :=
 plusStocks x u.federal.canDeduct u.california.canDeduct u.alternative.canDeduct u.stateAMT.canDeduct
def lines (x : StocksAndNOL) (v : Personal.Output) :=
 let us:=v.federal.line
 let ca:=v.california
 let tot:=x.market.short+x.market.long
 let all:History.Schedules:=⟨⟨x.market,us.agi-us.deduction⟩,⟨x.market,v.federal.audit.rawAMTI⟩,
                 ⟨tot,ca.worldAGI-ca.deduction⟩,⟨tot,ca.worldAMTI⟩⟩
 all
structure StockBooks where
 federalLimits : Limits
 operating : Used
 remainingCapital : History.Balances
 owner : Personal.Output
 deriving Repr,ToJson
def matched (x : StocksAndNOL) (before : Personal.Output) (u : Used) (v : Personal.Output) :=
 let s:=lines x v
 s.federal.beforeFloor==(claimF x before).taxableBefore172And199AAnd250-u.federal.canDeduct &&
 s.california.agiLessDeductions==(claimC x before).raw-u.california.canDeduct &&
 v.federal.audit.lossCarryRegular==(History.unused x.filing s).federal
def paidBooks (x : StocksAndNOL) (before : Personal.Output) (m : Limits) : Except String StockBooks :=
 let u:=stockBooks x before m
 if !paidAll x u then .error "Check AMT use separately when either AMT balance exceeds the available deduction."
 else (Personal.calculate (paidReturn x u)).bind fun v=>
  if matched x before u v then .ok ⟨m,u,History.unused x.filing (lines x v),v⟩
  else .error "Taxable income and Schedule D do not reconcile."
def stocksAndLoss (x : StocksAndNOL) : Except String StockBooks :=
 if !wageLimit x then .error "Check residence, 2025 wages, share sale classification and NOL vintages."
 else (Personal.calculate (plusStocks x 0 0 0 0)).bind fun before=>
   match deduct (claimF x before) with
   | some m=>paidBooks x before m
   | none=>.error "Unresolved modified taxable income."

def wageStocks (vintage : Nat) (large : Bool) : StocksAndNOL :=
 ⟨false,100000,⟨-700,-6300⟩,priorLot vintage 90000,
  [priorLot 2018 (if large then 105000 else 42000)],
  [priorLot vintage 40000],[priorLot 2018 40000],true,true⟩
end TaxLaw.CarryLaw
