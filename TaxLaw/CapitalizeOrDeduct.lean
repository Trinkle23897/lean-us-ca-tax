import TaxLaw.CorporateTaxLedger
import TaxLaw.CapitalExpenses
namespace TaxLaw.CompanyGroupLaw
open Lean
open Overhead (Site CapitalOutlay excepted siteCosts)
deriving instance Repr,ToJson,FromJson,DecidableEq for Overhead.Exception
deriving instance Repr,ToJson,FromJson for Site,CapitalOutlay

/-- The exception requires that the underlier allows the expense,
    including the taxpayer's §24383 election when applicable. -/
def newConstructionBar (x : CapitalOutlay) :=
    if x.restoringExhaustionAlreadyRecovered ||
       (x.newBuildingOrPermanentImprovement && !excepted true x.separatelyAuthorized)
    then x.amount else 0

def exceptionsCA : List Overhead.Exception :=
   [.mining,.research,.conservation,.fertilizer,.accessibility,.special24356_7]

theorem independent_restoration_bar (x : CapitalOutlay) (v : Nat) :
    some (newConstructionBar x)=some v ↔
    v=(if x.restoringExhaustionAlreadyRecovered ∨
      (x.newBuildingOrPermanentImprovement ∧ x.separatelyAuthorized∉exceptionsCA)
       then x.amount else 0) := by
   have exemption : excepted true x.separatelyAuthorized ↔ x.separatelyAuthorized∈exceptionsCA := by
     cases x.separatelyAuthorized <;> simp [excepted,exceptionsCA]
   simp [newConstructionBar];grind

structure AssetCharge where
   propertyTaxOrCarryingChargePaidOrAccrued : Bool
   chargeableUnderControllingRegulation : Bool
   electsUnderRegulation : Bool
   amount : Nat
   deriving Repr,ToJson,FromJson

/-- A positive result gives both the amount denied as a deduction
    and the amount to charge to capital. Use the competent taxing
    authority's regulations and election in each jurisdiction. -/
def electedToCapital (x : AssetCharge) :=
    if x.electsUnderRegulation && x.propertyTaxOrCarryingChargePaidOrAccrued &&
          x.chargeableUnderControllingRegulation then x.amount else 0

theorem election_binds_account (x : AssetCharge) (v : Nat) :
    some (electedToCapital x)=some v ↔
    v=(if x.propertyTaxOrCarryingChargePaidOrAccrued ∧
      x.chargeableUnderControllingRegulation ∧ x.electsUnderRegulation then x.amount else 0) := by
    simp [electedToCapital];grind

/-- Apply statutory demolition rule to net amounts only. A claimed
    override requires a separate resolution before these sections. -/
def treatedSite (x : Site) : Option (Option (Nat × Nat)) :=
   if x.previouslyExpensedUnderExpressStatutoryException>0 then none
   else if x.ownerOrLesseeOfStructureDemolished then some (some (Overhead.newSite x)) else some none

theorem owner_or_lessee_capitalizes (x : Site) (v : Option (Nat × Nat)) :
    treatedSite x=some v ↔ x.previouslyExpensedUnderExpressStatutoryException=0 ∧
    ((¬x.ownerOrLesseeOfStructureDemolished ∧ v=none) ∨
     (x.ownerOrLesseeOfStructureDemolished ∧ ∃ d,v=some (d,x.landBasis+d) ∧
       d=x.demolitionCosts+x.netLoss)) := by
   simp [treatedSite,Overhead.newSite,siteCosts];grind
end TaxLaw.CompanyGroupLaw
