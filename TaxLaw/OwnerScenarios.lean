import TaxLaw.OwnerReturn
namespace TaxLaw.OwnerBill
open Lean
open Quoted
-- Clearly separate the corporation's current taxable year from
-- the county's 2025–26 roll. Wages include any pay by the corporation.
def exampleOwner (elect late : Bool) (choice : OptionalSales.Election) : Facts :=
  let roll := CountyCharge.paidCase true false
  let car := OptionalSales.buyCar choice false true
  let payments := if late then roll.paidToCollector.map (fun p =>
    if p.paidToCollector.day = 31 then {p with paidToCollector := ⟨2026,1,2⟩} else p)
    else roll.paidToCollector
  let firm := if elect then Cases.sBusiness else
    {Cases.sBusiness with memberElects := false, deductiblePtePaid := 0, timelyJunePayment := 0}
  ⟨100000,5000,1200,firm,roll.plan,payments,if late then 876577 else 0,
     car.query.sales,car.purchase,true,true,true⟩

def another (wage : Nat) (elect : Bool) : Facts :=
  {exampleOwner elect false .receipts with wages := wage, employeeSDI := (12*wage+500)/1000}

def totals (v : Result) : Int × Int × Nat × Nat × Int :=
  let person := v.final.income.taxes
  (person.federal.line.netTax,person.california.netTax,v.entity.franchise,
      v.entity.electiveTax,v.personalAndEntityIncomeTaxes)

def measure (elect late : Bool) (choice : OptionalSales.Election) :=
  (file (exampleOwner elect late choice)).toOption.map totals
end TaxLaw.OwnerBill
