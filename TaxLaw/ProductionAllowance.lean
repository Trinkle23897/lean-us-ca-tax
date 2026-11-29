import TaxLaw.QualifiedProductionUse
namespace TaxLaw.ExpenseLaw
open Lean
open California (Date)
deriving instance Repr, ToJson, FromJson for Machine.Production

/-- Construction and acquisition include the binding-contract rules.
    For the used-property route count all qualified production users
    Jan 1 2021 through May 12 2025, ignoring the transformation test
    for that lookback. The fields in Production are after attribution. -/
structure FactoryElection where
  asset : Machine.Production
  totalBasis : Nat
  designated : Option Nat
  subjectTo168 : Bool
  disasterAreaDuring2030AndDeclared : Bool
  secretaryExtendedCutoff : Option Date
  deriving Repr, ToJson, FromJson

def FactoryElection.portion (f : FactoryElection) :=
 f.designated.getD f.asset.integralPortionOfUSNonresidentialFactory

def FactoryElection.cutoff (f : FactoryElection) :=
   max (if f.disasterAreaDuring2030AndDeclared then 20320101 else 20310101)
       ((f.secretaryExtendedCutoff.map Date.stamp).getD 0)

def FactoryElection.valid (f : FactoryElection) :=
   f.asset.serviceDate.valid && (f.secretaryExtendedCutoff.all Date.valid) &&
     f.portion≤f.asset.integralPortionOfUSNonresidentialFactory &&
     f.asset.integralPortionOfUSNonresidentialFactory≤f.totalBasis

def productionAllowed (f : FactoryElection) :=
 let x := f.asset
 f.subjectTo168 && !x.requiredADS && x.useIsTaxpayers && x.designatedOnValidElection &&
 x.producesQualifiedProductBySubstantialTransformation &&
 20250704<x.serviceDate.stamp && x.serviceDate.stamp<f.cutoff &&
 ((x.originalUser && Machine.inWindow x.constructionBegan && x.constructionBegan.stamp≤x.serviceDate.stamp) ||
  (x.armsLength179Purchase && !x.usedInRestrictedPeriodByAnyoneOrPreviouslyByBuyer &&
    Machine.inWindow x.purchased && x.purchased.stamp≤x.serviceDate.stamp))

def DatesAndActivities (f : FactoryElection) :=
 let x := f.asset
 let day := x.serviceDate.stamp
 let started := fun d : Date => d.valid ∧ 20250119<d.stamp ∧ d.stamp<20290101 ∧ d.stamp≤day
 (x.originalUser ∧ started x.constructionBegan ∨
  started x.purchased ∧ x.armsLength179Purchase ∧ ¬x.usedInRestrictedPeriodByAnyoneOrPreviouslyByBuyer) ∧
 day>20250704 ∧
 (day<20310101 ∨ (f.disasterAreaDuring2030AndDeclared ∧ day<20320101) ∨
  ∃ d, f.secretaryExtendedCutoff=some d ∧ day<d.stamp) ∧
 f.subjectTo168 ∧ ¬x.requiredADS ∧ x.useIsTaxpayers ∧
 x.producesQualifiedProductBySubstantialTransformation ∧ x.designatedOnValidElection

theorem property_and_disaster (f : FactoryElection) :
    productionAllowed f ↔ DatesAndActivities f := by
  unfold productionAllowed DatesAndActivities FactoryElection.cutoff Machine.inWindow
  cases f.secretaryExtendedCutoff <;> cases f.disasterAreaDuring2030AndDeclared <;> simp <;> grind

/-- One asset exclusive of land. The eligible portion reflects
    reasonable allocation after independently barred uses. QPP is
    its own class elected out of (k), (l), (m). The remaining basis
    alone is available for other depreciation. -/
structure PlantDepreciation where
  regular : Nat
  alternativeMinimum : Nat
  separateClassOutOfKLM : Nat
  leftForRecovery : Nat
  deriving DecidableEq, Repr, ToJson

def allowance168n (f : FactoryElection) : Option PlantDepreciation :=
 if !f.valid then none else
 let b := if productionAllowed f then f.portion else 0
 some ⟨b,b,b,f.totalBasis-b⟩

def PlantRule (f : FactoryElection) (v : PlantDepreciation) :=
   f.valid ∧ (DatesAndActivities f → v.regular=f.portion) ∧
     (¬DatesAndActivities f → v.regular=0) ∧
     v.alternativeMinimum=v.regular ∧ v.separateClassOutOfKLM=v.regular ∧
     v.leftForRecovery+v.regular=f.totalBasis

theorem qpp_no_double_allowance (x : FactoryElection) (v : PlantDepreciation) :
   allowance168n x=some v ↔ PlantRule x v := by
  obtain ⟨a,b,c,d⟩ := v
  have fits : x.valid → x.portion≤x.totalBasis := by
    simp [FactoryElection.valid];omega
  simp [allowance168n,PlantRule,←property_and_disaster]
  grind

theorem includes_regular_qpp (a : Machine.Production) (b : Nat)
    (fits : a.integralPortionOfUSNonresidentialFactory≤b) (valid : a.serviceDate.valid) :
    (allowance168n ⟨a,b,none,true,false,none⟩).map PlantDepreciation.regular=some (Machine.qpp a) := by
  simp [allowance168n, FactoryElection.valid, FactoryElection.portion,valid,fits,
        productionAllowed,FactoryElection.cutoff,Machine.qpp,Machine.factory]
  grind

def usedFactory (disaster : Bool) : FactoryElection :=
   ⟨⟨800000,true,true,false,⟨2018,5,1⟩,false,⟨2028,12,31⟩,true,false,
      ⟨2031,1,1⟩,true⟩,1000000,some 500000,true,disaster,none⟩
end TaxLaw.ExpenseLaw
