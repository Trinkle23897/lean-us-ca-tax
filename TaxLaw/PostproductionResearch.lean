import TaxLaw.ResearchComponentAndCosts
import TaxLaw.TradeEquipment
namespace TaxLaw.ExpenseLaw
open Lean
open Products (atleastHalf)

/-- Regulation 1532. One purchase in 2025, dollars.
    Prior financial year and the year after purchase, for one
    §512191 establishment (including intracompany revenue).
    For a nonprofit use allocated funds. Use counts include
    all hours, but count only California services/support
    as qualified. Exclude independently barred property. -/
structure Studio where
  preceding : Nat × Nat
  following : Nat × Nat
  qualifiedProperty : Bool
  servicesOrSupportHoursHere : Nat
  managementOrMarketingHours : Nat
  allHours : Nat
  certificateAndRequiredCopy : Bool
  removedOrConvertedWithinYear : Bool
  exemptPurchaseOnWrittenCertificate : Bool
  cost : Nat
  deriving Repr, ToJson, FromJson

def studioValid (x : Studio) :=
  x.preceding.1≤x.preceding.2 && x.following.1≤x.following.2 && x.allHours>0 &&
    x.servicesOrSupportHoursHere+x.managementOrMarketingHours≤x.allHours

def studioQualified (x : Studio) :=
  (atleastHalf x.preceding.1 x.preceding.2 || atleastHalf x.following.1 x.following.2) &&
  x.qualifiedProperty && x.certificateAndRequiredCopy &&
  atleastHalf x.servicesOrSupportHoursHere x.allHours &&
    !atleastHalf x.managementOrMarketingHours x.allHours && !x.removedOrConvertedWithinYear

def ExemptStudio (x : Studio) :=
  ((x.preceding.2>0 ∧ 2*x.preceding.1≥x.preceding.2) ∨
   (x.following.2>0 ∧ 2*x.following.1≥x.following.2)) ∧
   x.qualifiedProperty ∧ x.certificateAndRequiredCopy ∧
   x.allHours≤2*x.servicesOrSupportHoursHere ∧ 2*x.managementOrMarketingHours<x.allHours ∧
   ¬x.removedOrConvertedWithinYear

theorem management_exclusion (x : Studio) (well : studioValid x) :
   studioQualified x ↔ ExemptStudio x := by
 simp [studioValid] at well
 simp [studioQualified,atleastHalf,ExemptStudio];grind

/-- State exemption only; local, district and protected taxes
    continue to apply. A diversion is taxed as a purchaser's
    deemed retail sale at cost, with interest. -/
structure StudioSale where
  partialRateReliefCents : Nat
  deemedReceiptsSubjectToTaxAndInterest : Option Nat
  ineligibleResearchSupplies : Nat
  deriving DecidableEq, Repr, ToJson

def relief6378 (x : Studio) : Option StudioSale :=
  if !studioValid x then none else
  let pool := if studioQualified x then x.cost else 0
  let due := if x.removedOrConvertedWithinYear && x.exemptPurchaseOnWrittenCertificate then some x.cost else none
  some ⟨pool*5,due,pool⟩

theorem local_and_research (x : Studio) (v : StudioSale) :
    relief6378 x=some v ↔ studioValid x ∧
      (ExemptStudio x → v.partialRateReliefCents=5*x.cost ∧ v.ineligibleResearchSupplies=x.cost) ∧
      (¬ExemptStudio x → v.partialRateReliefCents=0 ∧ v.ineligibleResearchSupplies=0) ∧
      v.deemedReceiptsSubjectToTaxAndInterest=
          if x.exemptPurchaseOnWrittenCertificate ∧ x.removedOrConvertedWithinYear then some x.cost else none := by
  obtain ⟨a,b,d⟩ := v
  by_cases h : studioValid x
  · simp [relief6378,h,←management_exclusion x h];grind
  · simp [relief6378,h]

/-- All supplies in this entry are from that one purchase
    and have separately passed the federal supplies test. -/
def studioCosts (x : Studio) (sale : StudioSale) : QualifiedCost :=
   ⟨softwareIn .california,true,false,0,x.cost,sale.ineligibleResearchSupplies,0,0,false,false⟩

theorem when_postproduction_qualifies (x : Studio) (sale : StudioSale)
    (ok : relief6378 x=some sale) (exempt : ExemptStudio x) :
    expense41 false (studioCosts x sale)=some (100*x.cost) ∧
    expense41 true (studioCosts x sale)=some 0 := by
   have same := ((local_and_research ..).mp ok).2.1 exempt
   simp [expense41,studioCosts,same.2,qualifiedInquiry,geographic,softwareIn]

def editing (management : Nat) : Studio :=
   ⟨(40,100),(50,100),true,100,management,200,true,false,true,4000⟩
end TaxLaw.ExpenseLaw
