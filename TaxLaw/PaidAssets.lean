import TaxLaw.PropertyAdvice
import TaxLaw.AnnualHomeTax
namespace TaxLaw.SpecialAssets
open SourceReading Procedure Merchants Lean
inductive Levy where
 | aircraft (a : Aircraft)
 | mobile (m : Manufactured)
 | scheduled (horse : Horse)
 deriving Repr,ToJson,FromJson
def taxableBill : Levy → Except String Nat
 | .aircraft a => do
   let b ← aircraftRoll a
   if b.penaltyTenthsCent>0 || a.inventory then
     throw "Exclude valuation penalties and inventory from the personal payment example."
   return b.taxCents
 | .mobile m => do
   if m.dealerResaleAtBusiness then throw "Exclude dealer inventory."
   return (← mobile m).taxCents
 | .scheduled h => do
   let b ← horseTax h
   let some n := b.taxDollars | throw "Any separate ad valorem levy must be established independently."
   return n*100
def valueBased : Levy → Bool | .scheduled _ => false | _ => true
structure PersonalBill where
 levy : Levy
 personallyAssessedNoOverlapOrOtherDeductions : Bool
 datePaid : Date
 paidCents : Nat
 owner : Personal.Input
 deriving ToJson,FromJson,Repr
def deductible (b : PersonalBill) :=
 if valueBased b.levy && b.datePaid.year==2025 then b.paidCents/100 else 0
def updated (ledger : SALT.Ledger) (b : PersonalBill) :=
 {ledger with annualAdValoremPersonal:=ledger.annualAdValoremPersonal+deductible b}
theorem scheduled_no_addition (l : SALT.Ledger) (b : PersonalBill) (h : Horse) :
 updated l {b with levy:=.scheduled h}=l := by simp [updated,deductible,valueBased]
theorem payment_reaches_both (l : SALT.Ledger) (b : PersonalBill) :
 (SALT.split (updated l b)).federalBeforeCap=(SALT.split l).federalBeforeCap+deductible b ∧
 (SALT.split (updated l b)).stateBeforeLimit=(SALT.split l).stateBeforeLimit+deductible b := by
 simp only [SALT.split,updated,SALT.estimates]
 omega
structure Paired where
 billCents : Nat
 eligibleDollars : Nat
 paid2025Cents : Nat
 income : Personal.Output
 deriving Repr,ToJson
def personalPaid (b : PersonalBill) : Except String Paired := do
 let some ledger := b.owner.localTaxes? | throw "Supply the other personally paid taxes only."
 let tax ← taxableBill b.levy
 if !b.datePaid.valid || !b.personallyAssessedNoOverlapOrOtherDeductions ||
   b.datePaid.year<2025 || b.paidCents>tax || b.paidCents%100 != 0 then
   throw "Verify 2025 assessment, eligible assets, actual personal tax-only payment, date, units and no overlap."
 let income ← Personal.calculate {b.owner with localTaxes? := some (updated ledger b)}
 return ⟨tax,deductible b,if b.datePaid.year==2025 then b.paidCents else 0,income⟩
def sameAmount (kind : Nat) : PersonalBill :=
 let p := (Parcel.paidTwice false 8000).owner
 let other := p.localTaxes?.map (fun l => {l with domesticRealOther:=8000})
 let horse := {competing 12 false with priorStudFeesCents:=[1000000]}
 let k := match kind with
   | 0 => Levy.aircraft {generalPlane false false with marketCents:=10000000}
   | 1 => .mobile {leasedLot 25000 false with comparableWithAccessories:=107000}
   | _ => .scheduled horse
 ⟨k,true,if kind==2 then ⟨2025,2,5⟩ else if kind==0 then ⟨2025,8,14⟩ else ⟨2025,11,14⟩,
   100000,{p with localTaxes? := other}⟩
end TaxLaw.SpecialAssets
