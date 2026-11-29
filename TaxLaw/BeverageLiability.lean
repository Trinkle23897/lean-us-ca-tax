import TaxLaw.ExcisePeriods
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
structure Owner where
  importerOrProducer : Bool
  proprietorPossessorOrInterested : Bool
  interestOnlyCorporateStock : Bool
  maximumClassBpsOwnedOrControlled : Nat
  officerOrDirector : Bool
  bondedCustodianOrInTransitTo : Bool
  establishedRelief : Bool
def protectedOwner (p : Owner) :=
 p.interestOnlyCorporateStock && p.maximumClassBpsOwnedOrControlled≤1000 && !p.officerOrDirector
def liable (p : Owner) :=
 !p.establishedRelief && (p.importerOrProducer || p.bondedCustodianOrInTransitTo ||
     (p.proprietorPossessorOrInterested && !protectedOwner p))
inductive Lost where
  | theft | voluntary | unexplainedBottled | other
  deriving DecidableEq
structure Loss where
  priorToFullPhysicalRemoval : Bool
  type : Lost
  findingsAndProofSupplied : Bool
  foundNoRelevantMisconductOrNegligence : Bool
  supervisedVoluntary : Bool
  paidOrAccrued : Nat
  reimbursedForTax : Nat
def relieved (p : Loss) :=
 if !p.priorToFullPhysicalRemoval || !p.findingsAndProofSupplied then 0 else
 match p.type with
 | .theft => if p.foundNoRelevantMisconductOrNegligence then p.paidOrAccrued-p.reimbursedForTax else 0
 | .voluntary => if p.supervisedVoluntary then p.paidOrAccrued else 0
 | .unexplainedBottled => 0
 | .other => p.paidOrAccrued
theorem only_unreimbursed (p : Loss) (h : p.type=.theft) :
 relieved p ≤ p.paidOrAccrued-p.reimbursedForTax := by simp [relieved,h]; grind
structure FamilyUse where
  brewerAge : Nat
  localMinimumSalesAge : Nat
  householdQualifyingAdults : Nat
  personalNotSold : Bool
  familyGallonsAlreadyThisType : Nat
  currentGallons : Nat
def familyGallons (x : FamilyUse) :=
 if !x.personalNotSold || x.brewerAge < max 18 x.localMinimumSalesAge || x.householdQualifyingAdults==0 then 0
 else min x.currentGallons ((if x.householdQualifyingAdults==1 then 100 else 200)-x.familyGallonsAlreadyThisType)
def allowanceSix (excludeIndemnified : Bool) :=
 direct (fun p : Bool × Date × Date × Bool × Bool × Nat =>
   p.1 && p.2.1.stamp≤p.2.2.1.stamp && p.2.2.1.stamp≤(months p.2.1 6).stamp &&
      !(excludeIndemnified && p.2.2.2.1))
   (fun (_properReturnOrAuthorizedEventAndClaimant,_event,_claim,_taxCovered,paid,amount) =>
    (if paid then "Credit or refund without interest" else "Relief from liability",amount))
def noBenefit (p : Shipment) := {p with reduction:=.none}
theorem barred_relief (x : Shipment) : discount (noBenefit x)=0 := by simp [discount,benefit,noBenefit]
/-- 2025 Form 8906 line 2. Result in units of 1/900000 dollar. -/
def financeCost (wholesaler otherLiable : Bool) (directUSBottler storedByStateTitleRetained : Nat) :=
 (if wholesaler then directUSBottler else if otherLiable then storedByStateTitleRetained else 0)*29717
def lossCrossReference : Article "US:5003" :=
  ⟨onFacts relieved⟩
def priorLien : Article "US:5004" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
   let (existsAsSuch,paid,qualifiedPremises,listedWithdrawalOrUse,terminated5223e) := q
   existsAsSuch && !paid && !(qualifiedPremises && listedWithdrawalOrUse) && !terminated5223e)⟩
def responsible : Article "US:5005" :=
  ⟨onFacts liable⟩
def determination : Article "US:5006" :=
  ⟨direct (fun q : Bool × Date => q.1) (fun (_ordinaryWithdrawal,removed) => removed)⟩
def inBondLoss : Article "US:5008" :=
  ⟨onFacts relieved⟩
def financing : Article "US:5011" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    (financeCost q.1 q.2.1 q.2.2.1 q.2.2.2,900000,"Section 38 credit in dollars."))⟩
def familyWine : Article "US:5042" :=
  ⟨onFacts familyGallons⟩
def familyBeer : Article "US:5053" :=
  ⟨onFacts familyGallons⟩
def taxpayerWine : Article "US:5043" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
   let (unauthorized,transferred5362b,taken5362c,ordinaryImport) := q
   if unauthorized then "Immediate joint and several liability." else if transferred5362b || taken5362c then
   "Shift on removal to transferee or person withdrawing." else if ordinaryImport then "Importer." else "Cellar proprietor.")⟩
def wineRecovery : Article "US:5044" :=
  ⟨allowanceSix false⟩
def wineRegulation : Article "US:5045" :=
  ⟨onFacts (fun penaltyQuestion : Bool => if penaltyQuestion then "Chapter 51 J" else "Chapter 51 F")⟩
def beerTiming : Article "US:5054" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (unlawful,importNot5418,warehoused,exempt5053e) := q
    if exempt5053e then "Exempt." else if unlawful then "Immediately on production or import."
    else if importNot5418 then (if warehoused then "First warehouse removal." else "Import.")
    else "Brewer on removal for sale or consumption.")⟩
def beerExport : Article "US:5055" :=
  ⟨claimed "Domestic beer export proved. Allow drawback to brewer."⟩
def beerRepayment : Article "US:5056" :=
  ⟨allowanceSix true⟩
def returnExport : Article "US:5062" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1)
   (fun (_exportedAndWronglyCollected,_manufacturerWaiver,amount) => ("May refund exporter instead.",amount))⟩
def exterior : Article "US:5065" :=
  ⟨onFacts (fun withinExteriorBoundariesOfUS : Bool => withinExteriorBoundariesOfUS)⟩
def bondEntry : Article "US:5066" :=
  ⟨direct (fun q : Bool × Date => q.1)
     (fun (_qualifiedEntry,entryDate) => ("Deemed exported",entryDate))⟩
def unlawful : Article "US:5067" :=
  ⟨direct (fun p : Bool × Shipment => p.1) (fun (_unlawfulImportOrProduction,s) => netCharge (noBenefit s))⟩
def generalProcedures : Article "US:5068" :=
  ⟨Checkoff.shortName "Assessment, collection and refunds under subtitle F."⟩
end TaxLaw.DrinkTaxes
