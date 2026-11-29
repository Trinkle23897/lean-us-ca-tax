import TaxLaw.ThreePartnershipBooks
namespace TaxLaw.ConstructionLaw
open Lean
structure AcrossBooks where
  federal : Under7704
  caPersonal : Under7704
  caCompany : Under7704
  usAndStateSpecialTaxOnly : Nat
  deriving Repr,DecidableEq,ToJson
def compareFirm (x : Trading) : Except String AcrossBooks := do
  let some u := underCode .federal x | throw "Verify continuous annual gross income and election history, the year (2025 or 2026), the income classes and common predicates."
  let some c := underCode .californiaCorporate x | throw "Establish California sources and distributive shares."
  Except.ok ⟨u,u,c,u.treatment.partnershipTaxUS+c.treatment.partnershipTaxCA⟩
def ComparedFirm (x : Trading) (v : AcrossBooks) :=
  CalculatedYear .federal x v.federal ∧ CalculatedYear .californiaPersonal x v.caPersonal ∧
  CalculatedYear .californiaCorporate x v.caCompany ∧ CalculatedYear .codeAt2025 x v.caCompany ∧
  v.usAndStateSpecialTaxOnly=v.federal.treatment.partnershipTaxUS+v.caCompany.treatment.partnershipTaxCA
theorem firm_on_both_returns (x : Trading) (v : AcrossBooks) :
 compareFirm x=.ok v ↔ ComparedFirm x v := by
  have agree:=three_agree x
  cases v;unfold ComparedFirm
  simp only [←one_book,agree.1,←agree.2.1]
  cases u:underCode .federal x <;> cases c:underCode .californiaCorporate x <;>
    simp [compareFirm,u,c] <;>grind
def powerFirm (year : Nat) (old : Bool) : Trading :=
 let past : Past := ⟨if old then 1988 else year,year,[],true⟩
 let historic := (requiredStarts past).map (fun y => (y,Conform.QualificationYear.mk 100000 91000 false false false))
 let items : List Flow := [(.produced (.listedResourceOperation true true),890000),
    (.produced (.newRouteOnly .electricity45J),10000),(.other,100000)]
 ⟨true,false,false,false,{past with grossYearsIncludingPredecessors:=historic},items,
    false,false,false,⟨old,old,old,false,false⟩,!old,
    (900000,350000),[(70000,25000),(30000,25000)],true⟩
def isCompany (j : Adoption) (y : Nat) :=
   (underCode j (powerFirm y false)).map (fun p => p.treatment.assetsForStockThenLiquidation)
theorem common_then_diverge :
    isCompany .federal 2025=some true ∧ isCompany .californiaCorporate 2025=some true ∧
    isCompany .federal 2026=some false ∧ isCompany .californiaPersonal 2026=some false ∧
    isCompany .californiaCorporate 2026=some true := by decide +kernel
end TaxLaw.ConstructionLaw
