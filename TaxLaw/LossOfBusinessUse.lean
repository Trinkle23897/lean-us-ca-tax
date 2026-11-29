import TaxLaw.PassengerAndListedProperty
namespace TaxLaw.ExpenseLaw
open Lean
/-- Percentages in basis points, disjoint uses in taxpayer's
    trade. Restricted includes leasing to 5%-owners/related
    persons, their compensation, and compensation use by
    others without income inclusion and required withholding. -/
structure Listed where
  ordinaryTradeBP : Nat
  restrictedTradeBP : Nat
  aircraft : Bool
  regularDealerLeasingIt : Bool
  qualifiedInFirstYear : Option Bool
  earlierYearAlreadyFailed : Bool
  totalAllowedThroughLastYear : Nat
  priorWouldHaveBeenADS : Nat
  deriving Repr, ToJson, FromJson

def qualifyingUse (x : Listed) :=
   if x.aircraft && x.ordinaryTradeBP≥2500 then x.ordinaryTradeBP+x.restrictedTradeBP
   else x.ordinaryTradeBP

def failedPreviously (x : Listed) :=
   x.earlierYearAlreadyFailed || x.qualifiedInFirstYear==some false

/-- none for first-year history identifies the current year as
    the first year. A prior failure continues to mandate ADS. -/
structure ListingOutcome where
  useBP : Nat
  appliesToLessorOrUser : Bool
  mustUseADS : Bool
  excessInGrossIncome : Nat
  deriving DecidableEq, Repr, ToJson

def listedLimit (x : Listed) : Option ListingOutcome :=
 if x.ordinaryTradeBP+x.restrictedTradeBP>10000 ||
      (x.earlierYearAlreadyFailed && x.qualifiedInFirstYear.isNone) then none else
 let p := qualifyingUse x
 let ads := !x.regularDealerLeasingIt && (failedPreviously x || p≤5000)
 let firstDrop := ads && !failedPreviously x && x.qualifiedInFirstYear==some true
 some ⟨p,!x.regularDealerLeasingIt,ads,
          if firstDrop then x.totalAllowedThroughLastYear-x.priorWouldHaveBeenADS else 0⟩

def ListedRule (x : Listed) (v : ListingOutcome) :=
 let override := x.aircraft ∧ x.ordinaryTradeBP≥2500
 let old := x.earlierYearAlreadyFailed ∨ x.qualifiedInFirstYear=some false
 x.ordinaryTradeBP+x.restrictedTradeBP≤10000 ∧
 (x.earlierYearAlreadyFailed → x.qualifiedInFirstYear≠none) ∧
 (override → v.useBP=x.ordinaryTradeBP+x.restrictedTradeBP) ∧
 (¬override → v.useBP=x.ordinaryTradeBP) ∧
 (v.appliesToLessorOrUser ↔ ¬x.regularDealerLeasingIt) ∧
 (v.mustUseADS ↔ ¬x.regularDealerLeasingIt ∧ (old ∨ v.useBP≤5000)) ∧
 v.excessInGrossIncome=
   if ¬x.regularDealerLeasingIt ∧ v.useBP≤5000 ∧ x.qualifiedInFirstYear=some true ∧ ¬old
     then x.totalAllowedThroughLastYear-x.priorWouldHaveBeenADS else 0

theorem once_only_first_drop (x : Listed) (v : ListingOutcome) :
   listedLimit x=some v ↔ ListedRule x v := by
  obtain ⟨a,b,c,d⟩ := v
  simp [listedLimit,ListedRule,qualifyingUse,failedPreviously]
  grind

def airplane (p : Nat) : Listed := ⟨p,4000,true,false,some true,false,80000,30000⟩

theorem at_quarter_aircraft :
   listedLimit (airplane 2500)=some ⟨6500,true,false,0⟩ ∧
   listedLimit (airplane 2499)=some ⟨2499,true,true,50000⟩ ∧
   listedLimit {airplane 2500 with earlierYearAlreadyFailed:=true}=some ⟨6500,true,true,0⟩ :=
 by decide +kernel
end TaxLaw.ExpenseLaw
