import TaxLaw.MarineBill
import TaxLaw.Resale
import TaxLaw.RetailAccounts
namespace TaxLaw.JointCondition
open Lean
open Products
structure Maker where
  exempt501c3 : Bool
  primaryServiceDevelopmentallyDisabledOrSeverelyEmotionallyDisturbedChildren : Bool
  nondiscriminatoryRaceSexNationalityReligion : Bool
  handcraftedOrArtistic : Bool
  creatorInDescription : Bool
  creatorMemberOrClient : Bool
  irregularOrIntermittentSales : Bool
  profitsOnlyToPurposes : Bool
  deriving Repr,ToJson,FromJson

def charityStatus (q : Maker) :=
  q.exempt501c3 && q.primaryServiceDevelopmentallyDisabledOrSeverelyEmotionallyDisturbedChildren &&
  q.nondiscriminatoryRaceSexNationalityReligion
def articleMade (q : Maker) :=
  q.handcraftedOrArtistic && q.creatorInDescription && q.creatorMemberOrClient
def priceTreatment (q : Maker) (priceCents : Nat) :=
  charity (.art (charityStatus q) (articleMade q) q.irregularOrIntermittentSales q.profitsOnlyToPurposes priceCents)
theorem qualified_consumer (q : Maker) (c : Nat) :
    (priceTreatment q c).effect = .consumer ↔ charityStatus q ∧
      preview nonprofitShop [(1,articleMade q),(2,c ≤ 2000),
        (3,q.irregularOrIntermittentSales),(4,q.profitsOnlyToPurposes)] = some .trueOnly := by
  apply_list nonprofitShop
  simp [priceTreatment,charity,on]; grind

def allItems (q : Maker) (cents : List Nat) :=
  !cents.isEmpty && cents.all (fun p => (priceTreatment q p).effect == .consumer)
theorem no_purchase_exemption (q : Maker) (price : Nat) :
    (priceTreatment q price).effect ≠ .exemptBoth ∧
    (price > 2000 → (priceTreatment q price).effect = .noGrant) := by
  simp [priceTreatment,charity,on]; grind
theorem item_limit :
    let q : Maker := ⟨true,true,true,true,true,true,true,true⟩
    allItems q [2000,2000] ∧ ¬ allItems q [2001,1999] := by decide +kernel

open SalesAct California
theorem certificate_permitted (x : SalesAct.Excise) :
    fuelPermit x ↔ preview excisePaid
      [(2,2*x.wasEligible > x.priorPurchases),
       (3,x.similarBusiness && 2*x.expectedEligible > x.expectedPurchases),
       (4,x.permit)] = some .trueOnly := by
  apply_list excisePaid
  simp [fuelPermit]; grind

-- Separately assess a later nonrefundable use, even if the issuer
-- had not been eligible to give the certificate in the first place.
-- Additional consequences of misuse must be reviewed independently.
deriving instance Repr, ToJson, FromJson for SalesAct.Excise
structure ManufacturerTax where
  facts : SalesAct.Excise
  paidSection4081or4091 : Bool
  amountPaidCents : Nat
  reportingPeriodContainingUse : Nat
  taxLocation : Sales.Location
  useDate : California.Date
  deriving Repr,ToJson,FromJson
structure CertificateResult where
  mayIssue : Bool
  invalidIssuance : Bool
  exclusionByValidCertificateCents : Nat
  periodRecaptured : Option Nat
  useTax : Option Sales.Receipt
  deriving Repr,ToJson,DecidableEq
def mayCertify (x : ManufacturerTax) := x.paidSection4081or4091 && fuelPermit x.facts
def disqualifiedUse (x : ManufacturerTax) :=
  x.paidSection4081or4091 && x.facts.gaveCertificate && x.facts.usedNotEligible
def excludedExcise (x : ManufacturerTax) :=
  let levy := Shops.LevyKind.manufacturerExcise x.paidSection4081or4091
     (mayCertify x && x.facts.gaveCertificate)
  if Shops.excludedLevy levy then x.amountPaidCents else 0
theorem no_half_certificate (x : ManufacturerTax) (notEnough :
    2*x.facts.wasEligible ≤ x.facts.priorPurchases ∨
    2*x.facts.expectedEligible ≤ x.facts.expectedPurchases) :
    mayCertify x = false ∧ excludedExcise x = 0 := by
  simp [excludedExcise,Shops.excludedLevy,mayCertify,fuelPermit]; grind
end TaxLaw.JointCondition
