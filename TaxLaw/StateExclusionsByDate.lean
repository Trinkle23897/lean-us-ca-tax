import TaxLaw.WaterAndConstructionGrants
import TaxLaw.WaterServiceCapital
import TaxLaw.PreservedLand
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open Lender (Capital Treatment)
open Recovery (Customer TaxEffect)

/-- Keep annual applicability and amount separate. A claim without
    verified conformity in the component at issue cannot use the
    federal amount. The statutory referral still has a definite date. -/
structure AdoptionDay where
   transferOrReceipt : Date
   otherwiseProvidedFor136 : Bool
   deriving Repr,ToJson,FromJson

def stateReferral (k : Nat) (p : AdoptionDay) : Option Bool :=
    if !p.transferOrReceipt.valid then none else
    some ((k==118 && 1992≤p.transferOrReceipt.year) ||
       (k==136 && 1997≤p.transferOrReceipt.year && !p.otherwiseProvidedFor136))

theorem date_selects_statute (k : Nat) (x : AdoptionDay) (v : Bool) :
   stateReferral k x=some v ↔ x.transferOrReceipt.valid ∧
   (v ↔ (k=136 ∧ ¬x.otherwiseProvidedFor136 ∧ x.transferOrReceipt.year>1996) ∨
         (k=118 ∧ x.transferOrReceipt.year>1991)) := by
   simp [stateReferral]
   rw [Bool.eq_iff_iff (b:=v)];simp;grind

def currentCapital (x : AdoptionDay × Bool × Capital) : Option Treatment :=
    if stateReferral 118 x.1=some true ∧ x.2.1 then
      ProtectedLaw.waterReceipt x.2.2 else none

theorem matching_capital_component (x : AdoptionDay × Bool × Capital) (v : Treatment) :
   currentCapital x=some v ↔ x.1.transferOrReceipt.valid ∧ x.1.transferOrReceipt.year≥1992 ∧
      x.2.1 ∧ ProtectedLaw.CapitalEffect x.2.2 v := by
    simp [currentCapital,date_selects_statute,ProtectedLaw.utility_allocation];grind

def conservationSubsidy (p : AdoptionDay × Customer) : Option TaxEffect :=
    if stateReferral 136 p.1=some true then some (ExclusionLaw.power136 p.2) else none

theorem state_energy_subsidy (x : AdoptionDay × Customer) (v : TaxEffect) :
   conservationSubsidy x=some v ↔ x.1.transferOrReceipt.valid ∧ 1997≤x.1.transferOrReceipt.year ∧
    ¬x.1.otherwiseProvidedFor136 ∧
    (if x.2.dwellingInstallReducesUseOrImprovesDemand ∧ x.2.sellerOfPowerOrGasToPurchaserOrIndirect ∧
       ¬x.2.qualifyingFacility210PURPA then v.excluded=x.2.amount else v.excluded=0) ∧
    v.preventsDeduction=v.excluded ∧ v.preventsCredit=v.excluded ∧ v.reduceBasis=v.excluded ∧
    v.omitBasisIncrease=0 := by
   unfold conservationSubsidy
   split
   · rw [ExclusionLaw.lower_basis];simp [date_selects_statute] at *;grind
   · simp [date_selects_statute] at *;grind

def grantDay (year : Nat) : AdoptionDay := ⟨⟨year,1,1⟩,false⟩
end TaxLaw.CompanyGroupLaw
