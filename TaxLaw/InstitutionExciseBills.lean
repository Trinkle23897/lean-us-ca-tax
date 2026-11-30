import TaxLaw.CampusAndShelter

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def shelterRows (q : ListedParticipation) : TradeRows :=
  let a := priceParticipation q
  let start := a.bind (·.allocationStarts)
  let named := start.isSome
  let tax := named && q.withEntityTax
  let later := tax && q.later
  let early := tax && !q.later
  let higher := a.any (·.aggravated)
  let money := fun ok => valueIf ok ((a.map (·.entityLevyDollars)).getD 0 : Nat)
  let manager := valueIf named ((a.map (·.managersLevyDollars)).getD 0 : Nat)
  let profit := fun ok => valueIf ok q.allocableNetAfterTax
  let part := fun ok => ratioIf ok (3*q.allocableProceeds) 4
  let kind := fun k => traceIf (named && k==q.legalKind) "Statutory entity class"
  let officer := countIf tax q.knownApprovalsThisYearByDistinctManagers
  let listed := traceIf (named && (q.status==.listedAtEntry || q.later)) "Listed transaction"
  let report := traceIf (named && (q.status==.contractual || q.status==.confidential)) "Prohibited reportable transaction"
  [[money early],[money later],[manager],[money tax],[money (tax && !higher)],[profit tax],
   [profit early],[profit later,eventDateRow start],[part tax],[part early],[part later],
   [money higher],[profit higher],[part higher],[dateIf (early && q.partySince.stamp≤20060517) q.partySince],
   [manager],[kind q.legalKind],[kind .under501],[kind .charitable170],[kind .tribal],[kind .retirement4979],
   [kind .college529],[kind .deferral457b],[kind .contribution4973],[kind .able529A],
   [manager],[officer],[officer],[officer],[countIf (named && !tax) q.knownApprovalsThisYearByDistinctManagers],
   [money tax],[listed,report],[listed],[report],[listed],[report],[eventDateRow (if later then start else none)],
   [checkIf named "Confirm Treasury allocation and manager status"],[money tax,manager]]

structure CampusExcises where
  institution : CampusPortfolio
  currentExecutives : List ExecutivePayment
  listedIn2025 : List ListedParticipation
  deriving Repr, ToJson, FromJson

structure CampusBills where
  portfolio : SchoolEndowment
  executives : List ExecutiveCharge
  transactions : List ListedAssessment
  institutionCurrentCents : Nat
  managerDollars : Nat
  deriving Repr, DecidableEq, ToJson

def ownExcise (x : ExecutivePayment × ExecutiveCharge) :=
  ((x.1.payors.zip x.2.byPayor).map (fun (p,t) =>
    if p.relation==AffiliationRule.own then t.allocatedRemunerationTaxCents+t.separationTaxCents else 0)).sum

def schoolPayments (x : CampusExcises) : Option CampusBills := do
  guard ((x.institution.year==2025 || x.listedIn2025.isEmpty) &&
    x.currentExecutives.all (fun q => q.yearBegins==x.institution.year))
  let e ← campusTax x.institution
  let pays ← x.currentExecutives.mapM executiveCharge
  let listed ← x.listedIn2025.mapM priceParticipation
  let wages := ((x.currentExecutives.zip pays).map ownExcise).sum
  return ⟨e,pays,listed,100*(e.institutionTaxDollars+(listed.map (·.entityLevyDollars)).sum)+wages,
    (listed.map (·.managersLevyDollars)).sum⟩

def subsequentListing : ListedParticipation :=
  ⟨.under501,.laterListed ⟨2025,8,1⟩,⟨2010,5,21⟩,true,true,20000,40000,0⟩

def annualCampus : CampusExcises :=
  ⟨campusThreshold 2025,[{(coveredRollover 2025) with topFiveIn2025 := true}],[subsequentListing]⟩

theorem listing_after_entry_uses_regular_rate :
    (priceParticipation subsequentListing).map (·.entityLevyDollars) = some 6300 := by decide +kernel

def institutionBillRule (k : String) (x : CampusExcises) : Option (Resolution CampusBills) := do
  guard (["US:4960","US:4965","US:4968"].contains k)
  let r ← schoolPayments x
  return .onlyWhen true r r

theorem institutionBill_exact (k : String) (x : CampusExcises) (r : CampusBills) :
    resolve (institutionBillRule k) x = some r ↔ permits (institutionBillRule k) x r :=
  prescribed_effect _ _ _

inductive OrganizationCharges where
  | pay (facts : ExecutivePayment)
  | listed (facts : ListedParticipation)
  | endowment (facts : CampusPortfolio)
  deriving Repr, ToJson, FromJson

def campusTaxesPlan : OrganizationCharges → Plan TradeEffect
  | .pay x => ⟨"US:4960",executiveRows x⟩
  | .listed x => ⟨"US:4965",shelterRows x⟩
  | .endowment x => ⟨"US:4968",campusRows x⟩

abbrev campusTaxesRule := readPlan campusTaxesPlan
theorem campusTaxes_cases (k : String) (x : OrganizationCharges) (v : Judgments TradeEffect) :
    resolve (campusTaxesRule k) x = some v ↔ permits (campusTaxesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
