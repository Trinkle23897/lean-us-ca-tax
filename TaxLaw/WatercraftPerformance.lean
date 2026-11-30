import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
/-! Sales, construction, operation or leasing of a single craft.
In the lease case the transportation figure is the lessor's rental
receipts from transportation users. Receipts and cost in whole dollars.
Hour inputs can use any common time unit. -/
deriving instance Repr, ToJson, FromJson for WaterSale

def shipping (x : WaterSale) :=
 x.interstateForeignForHire && (x.yearlyReceipts > min 25000 (x.cost/10) || x.rebutTransport)
def fishing (x : WaterSale) :=
 x.regularCommercialFishingOutsideStateWaters && (x.fishingReceipts≥20000 || x.rebutFishing)
def offshore (x : WaterSale) :=
 x.functionalHours>0 && x.haulingForHireToOffshoreVesselsPlatformsHours≤x.functionalHours &&
 100*x.haulingForHireToOffshoreVesselsPlatformsHours≥80*x.functionalHours

def vesselTerms (x : WaterSale) :=
 claim (if x.leasedOrForLease then "6368.1" else "6368")
    x.watercraftOrComponentOrCoveredServices (!(fishing x || shipping x || offshore x))

theorem vessel_grounds (x : WaterSale) : water x=(vesselTerms x).classify := by
 have trans : shipping x ↔
    x.interstateForeignForHire ∧
      (x.rebutTransport ∨ 10*x.yearlyReceipts>x.cost ∨ x.yearlyReceipts>25000) := by
   simp [shipping];grind
 simp [water,vesselTerms,Terms.classify,claim,on,offshore,fishing];grind

def waterRelief (k : String) (x : WaterSale) := byNumber k (water x)

theorem marine_qualification (k : String) (x : WaterSale) (v : Effect) :
 waterRelief k x=some v ↔ entitlement (vesselTerms x) k v := by
 rw [waterRelief,vessel_grounds,authorized_effect]

def captain (lease : Bool) (hauling : Nat) : WaterSale :=
 ⟨true,lease,true,25000,275000,false,true,19999,false,hauling,100⟩

theorem offshore_independent :
 (water (captain true 79)).effect = .noGrant ∧
 (water (captain true 80)).effect = .exemptBoth ∧
 (water {captain false 79 with fishingReceipts:=20000}).effect = .exemptBoth ∧
 (water {captain true 79 with rebutTransport:=true}).effect = .exemptBoth := by decide +kernel
end TaxLaw.SaleExemptionsLaw
