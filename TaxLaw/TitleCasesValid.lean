import TaxLaw.ResidentDates
import TaxLaw.KinChecks
namespace TaxLaw.Assess
open Lean
def widowed (year : Nat) : Surviving :=
   ⟨.actual ⟨year,5,14⟩,false,true,true,true,⟨12000,7700⟩⟩
def warDate (vietnam : Bool) : Surviving :=
  {widowed 2024 with spouse := .missing ⟨true,⟨2025,4,20⟩,some ⟨2025,4,20⟩,some ⟨2022,12,31⟩,vietnam⟩}
def apartPair : Paired := ⟨⟨true,false⟩,none,true,true,true,⟨12000,7700⟩,true⟩
def atDeath : Paired :=
  {apartPair with atClose:=⟨false,false⟩,ifDeathThisYearAtDeath:=some ⟨true,false⟩, spouseNotMemberLastSixMonths:=false}
def singleFamily (d : Option Surviving) : TitleFacts :=
  ⟨{apartPair with atClose := ⟨false,false⟩},d,false,false,[⟨⟨12000,7700⟩,true,false,true,false,true,false⟩]⟩
def titleCase (year : Nat) : Titled :=
  let facts := singleFamily (some (widowed year))
  let filing := if (issueTitle facts).survivingSpouse then .qss else TaxCode.Individual.Filing.hoh
  let k := Cases.survivor.kin.map fun a => {a with marital:=.widowedNotRemarried year true}
  let h := {Cases.survivor.base.household with wages:=90000,filing}
  let p := {Cases.baseline with base:={Cases.baseline.base with household:=h},kin:=k}
  ⟨facts,p,true⟩
theorem different_year_end :
    (marry atDeath).map Married.marriedForA = some true ∧
    sameWidow (warDate false) = some true ∧ sameWidow (warDate true) = some false ∧
    designated (titleCase 2023) = .qss ∧ designated (titleCase 2022) = .hoh := by decide +kernel
theorem alien_spouse_only :
   let t := {singleFamily none with status:={apartPair with spouseNotMemberLastSixMonths:=false},
                                    spouseNonresidentAlienAnyTime:=true}
   (titleFor t).map TitleOrder.householdHead = some true ∧
   (titleFor t).map TitleOrder.unmarriedPartI = some false ∧
   (titleFor {t with filerNonresidentAlienAnyTime:=true}).map TitleOrder.householdHead = some false :=
    by decide +kernel
def pairAt (y : Nat) (part : Part) : PartnerFacts :=
   ⟨y,true,false,part,.other,false,false,none,false⟩
def basicTable (n : Int) : TableReading.Facts := ⟨{},.single,n,true,false⟩
def nativeCA := Taxable.StateQuery.individual .hoh 125000 (some 25000)
def familyElection : Taxable.Election :=
   ⟨⟨14,3000,true,0,true,false,1600,2950,0,none⟩,true,2950,false,true,0⟩
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
end TaxLaw.Assess
