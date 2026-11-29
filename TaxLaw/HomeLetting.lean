import TaxLaw.DwellingLimit

namespace TaxLaw.Dwelling
open Lean

structure CashHome where
  wages : Nat
  year : Lease
  /-- Single 42-year-old US citizen resident of CA. Positive
      investment rental outside §162. One home, same dollar
      expenses for all four books, no mortgage, no AMT items,
      no other income, dependents, special tax or credits.
      Standard deductions elected. Each day counted once. -/
  disjointAndSimpleReturnConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Taxed where
  home : Report
  result : Personal.Output
  deriving Repr, ToJson

def known (x : CashHome) :=
  let l := x.year
  let r := lease l
  x.disjointAndSimpleReturnConfirmed && covers l &&
    l.independentlyDeductiblePart == 0 && !l.rentToEmployerWorkingThere &&
    (calendar l.calendarBlocks).actual == (calendar l.calendarBlocks).fairForExpenses &&
    r.removedFromPassiveCalculation && r.rentalNet ≥ 0 &&
    x.wages ≥ 60000 && x.wages + r.rentalNet.toNat ≤ 200000

def combine (x : CashHome) : Except String Taxed := do
  if !known x then throw "Review dwelling day counts, deductions, loss, NIIT and filing circumstances"
  let h := lease x.year
  let y := h.rentalNet
  let u := {Loss.zero with wagesOneEarner := x.wages}
  return ⟨h,← Personal.calculate (Loss.simpleReturn u y y y y)⟩

def stay (n : Nat) : CashHome :=
  ⟨120000,⟨true,true,[marketLet n,ownUse 200],false,7000,0,200,21500,0,0,0⟩,true⟩

def coastal (doubleDays : Bool) : CashHome :=
  let count := if doubleDays then beach else [marketLet 85,ownUse 16,{count := 7}]
  ⟨120000,⟨true,true,count,false,9000,0,100,9900,0,0,0⟩,true⟩

theorem sublet_threshold :
    (lease (stay 14).year).rentalNet = 0 ∧
    (lease (stay 15).year).rentalNet = 5300 := by decide +kernel

end TaxLaw.Dwelling
