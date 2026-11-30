import TaxLaw.PatronageAndAllocations
import TaxLaw.HousingStock
namespace TaxLaw.CompanyGroupLaw
open Lean
open Dwelling (Stock Entitlement)
open California (Date)
deriving instance Repr,ToJson,FromJson for Stock
deriving instance ToJson for Entitlement

def housingAllocation (x : Stock) : Option (Option Entitlement) :=
   if x.company.gross<x.company.grossFromTenants || x.company.spent<x.company.forTenantProperty ||
     10000<x.company.minimumResidentialOrAncillaryBpsAllYear || x.shares=0 ||
     x.shares>x.outstandingIncludingTreasury || x.paidOrAccruedNotOtherwiseDeductible>x.paidTotal
    then none
   else some (if Dwelling.currentStock x then some (Dwelling.stockEffect x.paidUpAccepted x) else none)

/-- Exclude government shares and apartments and resolve right of
    occupancy, original issue value, alternative election and other
    incorporated restrictions under (b) before computing shares. -/
def properStock (x : Stock) :=
     0<x.shares ∧ x.shares≤x.outstandingIncludingTreasury ∧ x.paidOrAccruedNotOtherwiseDeductible≤x.paidTotal ∧
     x.company.grossFromTenants≤x.company.gross ∧ x.company.forTenantProperty≤x.company.spent ∧
     x.company.minimumResidentialOrAncillaryBpsAllYear≤10000

def residentialStock (c : Dwelling.Cooperative) :=
    c.everyStockholderHasDwellingRight ∧ c.classes=1 ∧ c.onlyEarningsUntilLiquidation ∧
      ((c.spent>0 ∧ 90*c.spent≤100*c.forTenantProperty) ∨ c.minimumResidentialOrAncillaryBpsAllYear≥8000 ∨
       (c.gross>0 ∧ 80*c.gross≤100*c.grossFromTenants))
   deriving Decidable

theorem tenancy_restrictions (x : Stock) (v : Option Entitlement) :
    housingAllocation x=some v ↔ properStock x ∧
    ((¬residentialStock x.company ∧ v=none) ∨
     (residentialStock x.company ∧ v=some (Dwelling.stockEffect x.paidUpAccepted x))) := by
   have e : Dwelling.tenantCorporation x.company ↔ residentialStock x.company := by
      simp [Dwelling.tenantCorporation,residentialStock];grind
   simp [housingAllocation,properStock,Dwelling.currentStock,e];grind

theorem basis_limited_depreciation (x : Stock) (v : Entitlement)
   (on : housingAllocation x=some (some v)) (paid : x.paidUpAccepted) :
    v.depreciation≤x.basisAtCloseIncludingCapital ∧
    v.depreciation+v.carryDepreciation=x.businessOrIncomeDepreciationOnLeaseStock+x.priorDisallowedDepreciation ∧
    v.dwellingExchangeNoRecognition=(Dwelling.stockEffect false x).dwellingExchangeNoRecognition := by
   obtain ⟨_,h⟩ := (tenancy_restrictions ..).mp on
   have e : v=Dwelling.stockEffect true x := by rw [paid] at h;grind
   rw [e];exact Dwelling.depreciation_cap x

def dwellingShares (space : Nat) : Stock :=
    ⟨Dwelling.residenceCompany space,true,5,100,20000,85000,false,none,none,7000,8500,
     3600,2000,4500,6000,false,false,true,false⟩

structure LeasePeriod where
   termUnder1001e2 : Bool
   createdOrAcquired : Date
   endOfYear : Date
   related267bOrEHoldsRemainder : Bool
   governed273 : Bool
   separateDividendRights305e1 : Bool
   exempt : Bool
   nonresidentAlienOrForeignCorporation : Bool
   incomeECI : Bool
   otherwiseDeductible : Nat
   adjustment167d : Nat
   deriving Repr,ToJson,FromJson

/-- For one homogeneous period after §167(d) allocation, return
    deduction denied, reduction of term basis, remainder increase. -/
def smallerTerm (x : LeasePeriod) :=
    x.termUnder1001e2 && x.related267bOrEHoldsRemainder && !x.governed273 &&
      !x.separateDividendRights305e1 && x.createdOrAcquired.stamp>19890727 &&
       x.endOfYear.stamp>19890727

def futureBasis (x : LeasePeriod) : Option (Nat × Nat × Nat) :=
    if !x.createdOrAcquired.valid || !x.endOfYear.valid || x.createdOrAcquired.stamp>x.endOfYear.stamp then none else
    let deny := if smallerTerm x then x.otherwiseDeductible else 0
    some (deny,deny,if x.exempt || (x.nonresidentAlienOrForeignCorporation && !x.incomeECI)
                then 0 else deny-x.adjustment167d)

theorem unequal_basis_adjustments (x : LeasePeriod) (v : Nat × Nat × Nat) :
    futureBasis x=some v ↔
    x.createdOrAcquired.valid ∧ x.endOfYear.valid ∧ x.createdOrAcquired.stamp≤x.endOfYear.stamp ∧
    v.1=(if 19890727<x.createdOrAcquired.stamp ∧ x.termUnder1001e2 ∧
          x.related267bOrEHoldsRemainder ∧ ¬x.governed273 ∧ ¬x.separateDividendRights305e1
             then x.otherwiseDeductible else 0) ∧ v.2.1=v.1 ∧
    v.2.2=(if ¬x.exempt ∧ (x.nonresidentAlienOrForeignCorporation → x.incomeECI)
                 then v.1-x.adjustment167d else 0) := by
    rcases v with ⟨n,q,r⟩
    simp [futureBasis,smallerTerm];grind

def leasedToAffiliate (eci : Bool) : LeasePeriod :=
    ⟨true,⟨2023,8,1⟩,⟨2025,12,31⟩,true,false,false,false,true,eci,2400,400⟩
end TaxLaw.CompanyGroupLaw
