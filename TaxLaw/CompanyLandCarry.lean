import TaxLaw.PuttingACarryToUse
import TaxLaw.ExamplesOfCompanies
import TaxLaw.IssuerMeasures
namespace TaxLaw.ConstructionLaw
open Lean
open EnterpriseLaw (Firm CompanyResult corporation CorrectAmounts)
structure Preserver where
  company : Firm
  claim : OneCarry
  deriving Repr,ToJson,FromJson
def addClaim (f : Firm) (a : Nat) : Firm :=
  {f with company:={f.company with state:={f.company.state with businessBelowTMT:=a}}}
def soleCredit (f : Firm) := CorpContact.creditFree f.company.state
structure LandReturn where
  applied : Use
  tax : CompanyResult
  deriving Repr,ToJson
def companyGift (x : Preserver) : Except String LandReturn := do
  if !soleCredit x.company then throw "Review ordering and other offsets before using a heritage carry."
  let some a := available25 true x.claim | throw "Review historic WCB approval, payment records and the unused balance."
  let t ← corporation (addClaim x.company a)
  let c := t.tax.california
  let some u := convertedCarry true x.claim a c.regular.toNat c.minimum.toNat
    | throw "No eligible tax blocked by the group ceiling, or invalid election."
  if c.credits != (u.disposition.current : Int) then
    throw "Amount at this credit's statutory turn does not match Form 100."
  return ⟨u,t⟩
def CompanyWithLand (x : Preserver) (r : LandReturn) :=
 let c := r.tax.tax.california
 soleCredit x.company ∧ ∃ a, available25 true x.claim=some a ∧
    CorrectAmounts (addClaim x.company a) r.tax ∧
    OneAllocation true x.claim a c.regular.toNat c.minimum.toNat r.applied ∧
    c.credits=r.applied.disposition.current ∧
    r.tax.tax.caTaxDeductibleFederally = Corp.deduct x.company.company.stateDeduction
        (c.regular - r.applied.disposition.current + c.amt)
theorem deduction_after_allocating (x : Preserver) (r : LandReturn) (h : companyGift x=.ok r) :
   CompanyWithLand x r := by
  simp only [companyGift] at h
  split at h <;> try contradiction
  rename_i only
  cases atHome : available25 true x.claim <;> simp only [atHome] at h <;> try contradiction
  rename_i a
  cases before : corporation (addClaim x.company a) <;>
    simp only [before,Bind.bind,Except.bind] at h <;> try contradiction
  rename_i t
  cases balance : convertedCarry true x.claim a t.tax.california.regular.toNat t.tax.california.minimum.toNat <;>
    simp only [balance] at h <;> try contradiction
  rename_i u
  split at h <;> try contradiction
  cases h
  have alloc := conversion_excludes_unavailable _ _ _ _ _ _ balance
  have tax := EnterpriseLaw.tax_from_both_books _ _ ((EnterpriseLaw.company_iff ..).mp before)
  refine ⟨by simpa using only,a,atHome,tax,alloc,by grind,?_⟩
  simp only [CorrectAmounts,addClaim] at tax
  grind

def grownCompany (profit : Nat) (convert : Bool) : Preserver :=
 let b := EnterpriseLaw.stable ⟨.operating,false⟩
 let c := b.company
 let a := {c.state.activities with sales:=⟨profit+180000,profit+180000⟩}
 let us := {c.us with adjustedFinancialIncome:=profit,
                      group := ⟨2020,List.replicate 5 ⟨12,0,0,180000⟩,false,none⟩}
 let f := {b with ledger23101:=[EnterpriseLaw.own a],
                  company:={c with operatingProfit:=profit,us,state:={c.state with activities:=a}}}
 ⟨f, makeCarry convert⟩
end TaxLaw.ConstructionLaw
