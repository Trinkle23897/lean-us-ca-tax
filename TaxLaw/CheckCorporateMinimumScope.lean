import TaxLaw.CheckCorporateCaliforniaCharge
import TaxLaw.CheckCorporateUnrelatedTariffs

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CorporateAMT

inductive Account where
  | franchise (year : CaliforniaYear)
  | income (year : CaliforniaYear)
  | unrelated (status : Unrelated.Organization)
  deriving Repr, ToJson, FromJson

inductive Track where
  | outside | chapter4_5S | regularFranchise | financial | bank | income
  | unrelatedOrganization | unrelatedTrust
  deriving Repr, ToJson, DecidableEq

def forSector (s : Sector) : Track := match s with
  | .bank => .bank
  | .financial => .financial
  | .corporation => .regularFranchise

def fromCharity : EntityIncomeLaw.Tariff → Track
  | .outside => .outside
  | .corporate => .unrelatedOrganization
  | .fiduciary => .unrelatedTrust

/-- Mere qualification to transact business, bringing only a §23153
    charge, is not franchise taxation measured by net income. -/
def regime : Account → Option Track
  | .franchise yr =>
    if !taxRecords yr then none else
    if yr.industry.sUnder23801 then some .chapter4_5S else
    if measuredFranchise yr || (coveredExit yr && outstanding yr)
      then some (forSector (sector yr.industry)) else some .outside
  | .income yr =>
    if !taxRecords yr then none else
    if yr.industry.sUnder23801 then some .chapter4_5S else
    if measuredIncome yr then some .income else some .outside
  | .unrelated x => (Unrelated.chapter x).map fromCharity

def FranchiseEvent (x : CaliforniaYear) := UnderTwo x ∨ (Dissolution x ∧ CountAtExit x)

def Classified : Account → Track → Prop
  | .franchise yr, t => taxRecords yr ∧
    ((yr.industry.sUnder23801 ∧ t = .chapter4_5S) ∨
     (¬yr.industry.sUnder23801 ∧
       ((¬FranchiseEvent yr ∧ t = .outside) ∨
        (FranchiseEvent yr ∧ ∃ s, BusinessSector yr.industry s ∧ t = forSector s))))
  | .income yr, t => taxRecords yr ∧
    ((yr.industry.sUnder23801 ∧ t = .chapter4_5S) ∨
     (¬yr.industry.sUnder23801 ∧
      ((UnderThree yr ∧ t = .income) ∨ (¬UnderThree yr ∧ t = .outside))))
  | .unrelated x, t => ∃ f, Unrelated.TaxClass x f ∧ fromCharity f = t

theorem chapter_and_measure (x : Account) (t : Track) : regime x = some t ↔ Classified x t := by
  cases x with
  | franchise yr =>
    simp [regime,Classified,FranchiseEvent,← leasing_exception,←(change_year yr).1,
      ←exit_charge,←only_untaxed_cessation]
    grind
  | income yr =>
    simp [regime, Classified, ←(change_year yr).2]
    grind
  | unrelated u => simp [regime,Classified,Option.map_eq_some_iff,Unrelated.charitable_tariff]

structure Scope where
  taxpayer : Track
  modifiedPartVIAsOf : Option Nat
  deriving Repr, ToJson, DecidableEq

def referenceDate (t : Track) : Scope :=
  ⟨t, if t == .outside || t == .chapter4_5S then none else some 20150101⟩

theorem federal_date (x : Account) (v : Scope) :
    (regime x).map referenceDate = some v ↔ Classified x v.taxpayer ∧
      (v.taxpayer ∈ [Track.chapter4_5S,.outside] → v.modifiedPartVIAsOf = none) ∧
      (v.taxpayer ∉ [Track.chapter4_5S,.outside] → v.modifiedPartVIAsOf = some 20150101) := by
  cases v
  simp [Option.map_eq_some_iff,referenceDate,←chapter_and_measure]
  grind

def classify := established "核实课税期间、经营制度、终止文件和 FTB 免税决定" federal_date
  (.franchise (activeCalifornia {bank with sUnder23801 := true}))

theorem switch_uses_income_market :
    regime (.franchise (switchYear .commence)) = some .outside ∧
    regime (.income (switchYear .commence)) = some .income ∧
    regime (.franchise (endedCalifornia bank)) = some .outside ∧
    regime (.franchise (endedCalifornia financial)) = some .financial := by decide +kernel

end CorporateAMT
end TaxLaw.CheckCorporate
