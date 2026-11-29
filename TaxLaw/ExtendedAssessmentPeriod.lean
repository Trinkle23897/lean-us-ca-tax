import TaxLaw.EarlierConstructionContracts
import TaxLaw.ContactAssessment
namespace TaxLaw.AnnualTaxLaw
open Lean
open TaxableYear
deriving instance Repr,ToJson,FromJson for TaxableYear.Assessment

/-- Unadjusted end of the longer statutory period. Holidays and tolling,
    if applicable, must be resolved separately. -/
def noticeLimit (x : TaxableYear.Assessment) : Option Nat :=
  if x.filed.valid && x.npaMailed.valid && x.normalLastDay.valid
  then some (outsideDate x).stamp else none

def afterOpenYear (x : TaxableYear.Assessment) := 20110801≤x.npaMailed.stamp ∧ x.notClosed20110801

theorem longer_of_two_periods (x : TaxableYear.Assessment) (v : Nat) :
    noticeLimit x=some v ↔ x.filed.valid ∧ x.npaMailed.valid ∧ x.normalLastDay.valid ∧
       Rules.Clauses (x.covered19755 ∧ 2000≤x.filed.year) (afterOpenYear x)
         x.normalLastDay.stamp
         (max x.normalLastDay.stamp (Procedure.months x.filed 96).stamp)
         (max x.normalLastDay.stamp (Procedure.months x.filed 144).stamp) v := by
  have h : (California.Date.mk 2011 8 1).stamp=20110801 := rfl
  simp [noticeLimit,outsideDate,alternativeYears,afterOpenYear,Rules.Clauses,h];grind

def deprivation (p : Charity.Preservation) : Bool :=
  !Charity.historic p.land && p.tiers.any fun t => !Charity.admitted true p.date false t

/-- Relate the tier decision to the longer period under RTC §19755.
    The caller supplies a proposed assessment related to this transaction. -/
def classified (p : Charity.Preservation) (x : TaxableYear.Assessment) :=
  {x with covered19755 := x.covered19755 ||
    (Charity.limitations true (deprivation p) p.date).contains "CA:19755"}

theorem statutory_listing_for_assessment (p : Charity.Preservation) (x : TaxableYear.Assessment)
    (actual : p.date.valid) (since : 20240101≤p.date.stamp) :
    (classified p x).covered19755 ↔ x.covered19755 ∨ (¬Charity.historic p.land ∧
        ∃ t∈p.tiers, ¬meetsTier true p t) := by
  have deny : deprivation p ↔ ¬Charity.historic p.land ∧ ∃ t∈p.tiers, ¬meetsTier true p t := by
    simp only [←tests_at_each_tier]
    cases h : Charity.historic p.land <;> simp [deprivation,h]
  simp only [←deny,classified]
  cases e : deprivation p <;> simp [Charity.limitations,actual,since]

def filingLimit (later : Bool) : TaxableYear.Assessment :=
  ⟨⟨2005,2,23⟩,if later then ⟨2011,8,1⟩ else ⟨2011,7,31⟩,⟨2009,2,23⟩,true,true⟩
end TaxLaw.AnnualTaxLaw
