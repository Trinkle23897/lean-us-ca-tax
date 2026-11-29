import TaxLaw.TradeSheet
namespace TaxLaw.TradeParts
open Lean
def third : Markets.Fraction := ⟨1,3⟩
def everything : Markets.Fraction := ⟨1,1⟩
def baseline : Case :=
  ⟨.single,300000,0,150000,[],[],none,⟨true,true,true⟩,.sCompany everything everything,0,0,[],true⟩

def changes (corrected delay : Nat) :=
  {baseline with payroll := [wageLine 20000 corrected delay]}

def present : QBI.Asset := ⟨900000,true,true,true,⟨2023,1,1⟩,2030,false,200,false⟩
def acquired (price : Nat) : Case :=
  {baseline with
    assets := [present], interest := .partnership third third third,
    eligible743adjustments := [((price:Int)-250000,(price:Int)-300000)]}

def trust (dni paid : Nat) :=
  {changes 40000 60 with
    tradeIncome := -30000, eligibleREIT := 8000, qualifiedPTP := -4000,
    assets := [present], interest := .estateOrTrust dni paid, reportedToHolder := ⟨false,true,true⟩}

def replaced (year : Nat) :=
  let asset := {present with placed := ⟨2025,1,2⟩}
  {baseline with exchange? := some ⟨⟨year,12,31⟩,2024,asset,800000,800000,800000,100000,0⟩}

theorem price_limits :
    (deduction (acquired 350000)).toOption.map Sheet.deductionAtHolder = some 8750 ∧
    (deduction (acquired 200000)).toOption.map Sheet.deductionAtHolder = some 6250 ∧
    (deduction (replaced 2015)).toOption.map Sheet.deductionAtHolder = some 22500 ∧
    (deduction (replaced 2014)).toOption.map Sheet.deductionAtHolder = some 2500 := by decide +kernel

theorem amended_limits :
    (deduction (changes 40000 60)).toOption.map Sheet.deductionAtHolder = some 20000 ∧
    (deduction (changes 40000 61)).toOption.map Sheet.deductionAtHolder = some 10000 ∧
    (deduction (changes 10000 61)).toOption.map Sheet.deductionAtHolder = some 5000 := by decide +kernel
end TaxLaw.TradeParts
