import TaxLaw.DepositInterest
import TaxLaw.Depletion
namespace TaxLaw.BondLaw
open Lean
inductive Resource where
 | oilOrGasWell (producerOfCrudeOil blocked613AcByD2or4 : Bool)
 | exploration617a | development616a
 deriving Repr,DecidableEq,FromJson,ToJson
structure ExpensePeriod where
 category : Resource
 within291 : Bool
 paidOrIncurred : California.Date
 otherwiseEligible : Nat
 -- First month offset from month of payment, 0 includes payment.
 first : Nat
 count : Nat
 deriving Repr,FromJson,ToJson
def bannedStateWell (ca : Bool) (x : ExpensePeriod) :=
 ca && x.paidOrIncurred.year≥2024 &&
 (match x.category with | .oilOrGasWell _ _=>true | _=>false)
def specialPeriod (x : ExpensePeriod) :=
 x.within291 && match x.category with
 | .oilOrGasWell p r=>p && r
 | _=>true
def activeMonths (s : ExpensePeriod) := min s.count (60-s.first)
structure MineralDeduction where
 immediate : Nat
 ratableAlso1254 : Nat
 section611BasisExclusion : Bool
 deriving Repr,DecidableEq,FromJson,ToJson
-- Monetary results are two-hundredths of an input unit.
-- Denial covers this deduction only. Capitalized basis is separate.
def projectCosts (ca : Bool) (x : ExpensePeriod) : Option MineralDeduction :=
 if !x.paidOrIncurred.valid || x.count==0 then none
 else if bannedStateWell ca x then some ⟨0,0,false⟩
 else if specialPeriod x then some ⟨if x.first==0 then 140*x.otherwiseEligible else 0,
                                     activeMonths x*x.otherwiseEligible,true⟩
 else some ⟨if x.first==0 then 200*x.otherwiseEligible else 0,0,false⟩
theorem expense_months (ca : Bool) (x : ExpensePeriod) (v : MineralDeduction) :
 projectCosts ca x=some v ↔ x.paidOrIncurred.valid ∧ x.count>0 ∧
 (if bannedStateWell ca x then v=⟨0,0,false⟩ else
  (v.immediate=if x.first>0 then 0 else if specialPeriod x then 140*x.otherwiseEligible else 200*x.otherwiseEligible) ∧
  v.section611BasisExclusion=specialPeriod x ∧
  v.ratableAlso1254=(if specialPeriod x then (min 60 (x.first+x.count)-min 60 x.first)*x.otherwiseEligible else 0)) := by
 have t : activeMonths x = min 60 (x.first+x.count)-min 60 x.first := by unfold activeMonths;omega
 cases v; simp [projectCosts,t];grind
theorem over_five_years (ca : Bool) (x : ExpensePeriod) (v : MineralDeduction)
 (ok : projectCosts ca x=some v) (openRule : ¬bannedStateWell ca x)
 (start : x.first=0) (months : 60≤x.count) :
 v.immediate+v.ratableAlso1254=200*x.otherwiseEligible := by
 have z:=((expense_months ca x v).mp ok).2.2
 simp [openRule,start,Nat.min_eq_left months] at z
 grind
def costPeriod (yr m : Nat) : ExpensePeriod :=
 ⟨.oilOrGasWell true true,true,⟨yr,m,1⟩,400000,0,13-m⟩
-- Regular corporate percentage depletion. Return whether
-- this category survives §24831 and the §291 reduction in fifths.
structure Ore where
 kind : Extraction.Mineral
 ironOreIncludingForeignWhereApplicable : Bool
 corporateRule : Bool
 firstDayTaxYear : Nat
 eligible613Before291 : Nat
 yearEndBasisBeforeDepletion : Nat
 deriving Repr,FromJson,ToJson
def survives (ca : Bool) (x : Ore) :=
 !ca || x.firstDayTaxYear<20240101 || !Extraction.removed x.kind
def oreReduced (ca : Bool) (x : Ore) :=
 (survives ca x, if survives ca x && x.corporateRule &&
    (x.ironOreIncludingForeignWhereApplicable || x.kind==.ironUS || x.kind==.coal) then
   x.eligible613Before291-x.yearEndBasisBeforeDepletion else 0)
theorem coal_and_iron (ca : Bool) (x : Ore) (v : Bool × Nat) :
 some (oreReduced ca x)=some v ↔
 (¬v.1 ↔ ca ∧ 20240101≤x.firstDayTaxYear ∧ Extraction.removed x.kind) ∧
 (if v.1 ∧ x.corporateRule ∧ (x.kind=.coal ∨ x.kind=.ironUS ∨ x.ironOreIncludingForeignWhereApplicable)
 then v.2+min x.eligible613Before291 x.yearEndBasisBeforeDepletion=x.eligible613Before291
 else v.2=0) := by
 rcases v with ⟨b,n⟩; simp [oreReduced,survives];grind
end TaxLaw.BondLaw
