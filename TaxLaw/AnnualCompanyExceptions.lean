import TaxLaw.LastFranchisePeriod
namespace TaxLaw.EnterpriseLaw
open Lean
open CorpContact (Formation)
structure IndexChange where
  taxYear : Nat
  priorSales : Nat
  priorProperty : Nat
  priorWages : Nat
  indexChangeBps17041h : Int
  deriving Repr,ToJson,FromJson
abbrev Three := Nat × Nat × Nat
def revise (x : IndexChange) :=
    CorpContact.limits x.taxYear x.priorSales x.priorProperty x.priorWages x.indexChangeBps17041h
def Indexed (x : IndexChange) (r : Option Three) :=
   let h := fun n => Definitions.indexCA n x.indexChangeBps17041h
   (x.taxYear < 2011 ∧ r = none) ∨ (x.taxYear = 2011 ∧ r = some (500000,50000,50000)) ∨
    (2012 ≤ x.taxYear ∧ r = some (h x.priorSales,h x.priorProperty,h x.priorWages))
theorem index_from_2012 (x : IndexChange) (r : Option Three) :
    some (revise x) = some r ↔ Indexed x r := by
   unfold revise Indexed CorpContact.limits;grind
structure Organization where
   classOf : Formation
   subsidiary : Bool
   old1999Rule : Bool
   deriving Repr,ToJson,FromJson
def idAllows (q : Organization) := CorpContact.forNewCorp q.classOf q.subsidiary q.old1999Rule
theorem can_be_new (q : Organization) (b : Bool) :
   some (idAllows q) = some b ↔
    (b ↔ q.classOf = .general ∧ (¬q.old1999Rule ∨ ¬q.subsidiary)) := by
  have k := CorpContact.new_exclusions q.classOf q.subsidiary q.old1999Rule
  unfold idAllows;grind
structure CoOp where
    nonprofitUnderFoodAndAg54001 : Bool
    organizedYear : Nat
    first54042bCertifiedTaxableYearIndex : Option Nat
    consecutiveTaxYearIndex : Nat
    deriving Repr,ToJson,FromJson
def suspended (x : CoOp) :=
    x.nonprofitUnderFoodAndAg54001 && 1994 ≤ x.organizedYear &&
     x.first54042bCertifiedTaxableYearIndex.any
        (fun i => i ≤ x.consecutiveTaxYearIndex && x.consecutiveTaxYearIndex - i < 5)
theorem five_consecutive_periods (x : CoOp) (v : Bool) :
   some (suspended x) = some v ↔ (v ↔ x.nonprofitUnderFoodAndAg54001 ∧ 1994 ≤ x.organizedYear ∧
     ∃ n, x.first54042bCertifiedTaxableYearIndex = some n ∧ n ≤ x.consecutiveTaxYearIndex ∧
        x.consecutiveTaxYearIndex ≤ n+4) := by
   cases p : x.first54042bCertifiedTaxableYearIndex <;> cases v <;> simp [suspended,p] <;> grind
structure ServiceYear where
    owner : Franchise.Military
    yearBeginning : Nat
    deriving Repr,ToJson,FromJson
def serviceWaived (p : ServiceYear) :=
     (CorpContact.mayDefineCessation p.yearBeginning,Franchise.deployment p.yearBeginning p.owner)
theorem temporary_war_rule (p : ServiceYear) (v : Bool × Bool) :
    some (serviceWaived p) = some v ↔
     (v.1 ↔ 2020 ≤ p.yearBeginning ∧ p.yearBeginning < 2030) ∧
     (v.2 ↔ v.1 ∧ CorpContact.called p.owner ∧ p.owner.totalCAIncome ≤ 250000 ∧
              (p.owner.net24341 < 0 ∨ p.owner.stopped)) := by
    have a := (temporary_authority p.owner p.yearBeginning).1
    have b := CorpContact.deployment_rule p.owner p.yearBeginning
    cases v;unfold serviceWaived;grind
end TaxLaw.EnterpriseLaw
