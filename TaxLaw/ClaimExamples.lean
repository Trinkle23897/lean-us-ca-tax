import TaxLaw.CheapestPair
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual
-- IRS Pub. 525 (2025), example 40. The list of taxable incomes
-- does not assert any companion California return.
def fed40 (useSheet : Bool) (t : Int) :=
   (if useSheet then C.line16Tax .single t else C.scheduleTax .single t).toNat
def claim40 (useSheet : Bool) : Restore :=
  let p : Unchanged24 := ⟨.single,15000,0⟩
  let basis := paidBasis false [⟨500000,true,false⟩]
  ⟨basis,fed40 useSheet 44950,fed40 useSheet 49950,
      [⟨2024,.chapterOne,liability24 false p 0,liability24 false p 500000,true,[]⟩],
      [],[],0,true,false⟩
theorem publication_and_table :
    let a := claim40 false
    let b := claim40 true
    a.withDeduction = 5156 ∧ a.withoutDeduction = 5903 ∧ priorAmount a = 568 ∧
    b.withDeduction = 5159 ∧ b.withoutDeduction = 5909 ∧ priorAmount b = 568 ∧
    (useLedger false a).choseCredit = false ∧ (useLedger false b).choseCredit = false := by decide +kernel

-- Synthetic households. Charity is cash donated to qualifying
-- public charities. The earlier salary is subject to both taxes.
def wageRepayment (gross24 gross25 cash repaidCents : Nat) : PaidBack :=
   let h := {Cases.baseline.base.household with wages:=gross25,charitableCash:=cash}
   let taxpayer := {Cases.baseline with base:={Cases.baseline.base with household:=h}}
   ⟨taxpayer,.bothSingleResidentSalaryStandard gross24,[⟨repaidCents,true,true⟩],true,true,true⟩
def narrow (caTaxed : Bool) : PaidBack :=
   {wageRepayment 75000 100000 6000 500000 with
     previousYear:=.computedBasesNoOtherChanges ⟨.single,60400,0⟩ ⟨.single,69460,149⟩
     repaid:=[⟨200000,true,caTaxed⟩,⟨300000,true,caTaxed⟩]}
def little (plus : Bool) : PaidBack :=
   {wageRepayment 75000 90000 19000 0 with
     repaid:=[⟨150000,true,true⟩,⟨if plus then 150001 else 150000,true,true⟩]}
def lossesExample (delta : Nat) : Restore :=
   let q := claim40 true
   {q with withoutDeduction:=420,withDeduction:=0
           fromCurrentNOLCarryback:=[⟨2023,.chapterOne,delta,0,true,[⟨.operating,2025,true,false⟩]⟩]
           currentRemainingOperating:=0 }
def utilityExample (s : Bool) : Restore :=
  {claim40 true with
     fromExclusion:=[⟨2024,if s then .personalCalifornia else .chapterOne,1571,1003,true,[]⟩]
     basis:=⟨true,true,true,[500000],.stockInTrade,true,.threatenedOrImminentLitigation⟩}
end TaxLaw.Assess
