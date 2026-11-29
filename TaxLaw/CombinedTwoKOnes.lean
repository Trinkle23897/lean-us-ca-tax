import TaxLaw.EachMemberAndCredit
namespace TaxLaw.MembersLaw
open Lean
open PteLedger

structure FamilyOfReturns where
  company : EntityBook
  first : SeparateReturn
  second : SeparateReturn
  twoIndividualsAndLLCIncludingFee : Int
  deriving Repr,ToJson

def together (x : TwoMembers) : Except String FamilyOfReturns := do
  let firm ← books x
  let first ← eachMember x firm x.first firm.firstCredit
  let second ← eachMember x firm x.second firm.secondCredit
  return ⟨firm,first,second,first.filed.income.netTax+second.filed.income.netTax+
    firm.election.procedure.amountWithOtherTaxOrFee⟩

def Three (x : TwoMembers) (v : FamilyOfReturns) :=
  books x = .ok v.company ∧ FiledPerson x v.company x.first v.company.firstCredit v.first ∧
    FiledPerson x v.company x.second v.company.secondCredit v.second ∧
    v.twoIndividualsAndLLCIncludingFee =
      v.first.filed.income.netTax+v.second.filed.income.netTax+v.company.election.procedure.amountWithOtherTaxOrFee
theorem three_filings (x : TwoMembers) (v : FamilyOfReturns) : together x = .ok v ↔ Three x v := by
  unfold Three
  rw [←single_person,←single_person]
  constructor
  · intro h
    unfold together at h
    cases b : books x <;> simp only [b,Bind.bind,Except.bind] at h
    · cases h
    rename_i c
    cases p : eachMember x c x.first c.firstCredit <;> simp only [p] at h
    · cases h
    cases q : eachMember x c x.second c.secondCredit <;> simp only [q] at h
    · cases h
    cases h
    exact ⟨rfl,p,q,rfl⟩
  · rintro ⟨b,p,q,s⟩;simp only [together,Bind.bind,Except.bind,b,p,q,←s];rfl

def twoParties (spring one : Bool) : TwoMembers :=
  let c := (Reciprocal.wages "NY" true 2400).overlap
  let d := (Reciprocal.wages "OR" false 9000).overlap
  let p : Person := ⟨true,90000,30000,15000,true,some c,[]⟩
  let q : Person := ⟨false,80000,0,15000,!one,some {d with
    californiaAmount := 100000, otherAmount := 92000,adjustedIncomeTaxedThere := 168000},[]⟩
  let a := deposit "initial" (initial false) 2000
  let b := deposit "rest" (if spring then payBalance else ⟨2025,12,31⟩) (if one then 7300 else 16600)
  let e := {record false spring with deposits := [a,b]}
  ⟨360000,170900,p,q,4000,e,true,true,true⟩

def twoWithout :=
  let x := twoParties false false
  {x with payments := {x.payments with deposits := [], originalWith3804AndTaxLine := false}}
def twoShort :=
  let x := twoParties false false
  {x with priorPteTax := 4001}
def carriedFirst :=
  let x := twoParties false false
  {x with first := {x.first with previousCredits := [⟨false,2022,2000⟩]}}
def ownerComparison (v : SeparateReturn) :=
  let f := v.filed.income
  let c := f.california
  (f.federal.line.netTax,c.netTax,f.federal.line.agi,c.worldAGI,c.source.agi,c.creditsUsed.otherState,
   v.filed.account.applied,total Lot.available v.filed.account.carry)
def businessComparison (q : TwoMembers) := (together q).map fun b =>
  (b.company.election.procedure.amountWithOtherTaxOrFee,ownerComparison b.first,ownerComparison b.second,
     b.twoIndividualsAndLLCIncludingFee)
end TaxLaw.MembersLaw
