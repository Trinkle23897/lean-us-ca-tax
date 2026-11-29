import TaxLaw.CarrierTax
namespace TaxLaw.Insurers
open Lean SourceReading

structure ClassificationBook where
  lifeReserves816b : Nat
  unearnedAndUnpaidNotInLife : Nat
  ofThoseNoncancelableOrGuaranteedRenewable : Nat
  otherRequiredReserves : Nat
  qualifiedLoansOutstanding : Nat
  noPermanentGuaranteeLife : Nat
  noPermanentGuaranteeOther : Nat
  deriving Repr, ToJson, FromJson

def classOK (y : ClassificationBook) :=
  y.noPermanentGuaranteeLife+y.qualifiedLoansOutstanding ≤ y.lifeReserves816b &&
    y.noPermanentGuaranteeOther ≤ y.otherRequiredReserves &&
    y.ofThoseNoncancelableOrGuaranteedRenewable ≤ y.unearnedAndUnpaidNotInLife
def lifeBucket (y : ClassificationBook) := y.lifeReserves816b-y.noPermanentGuaranteeLife-y.qualifiedLoansOutstanding
def numerator (y : ClassificationBook) := lifeBucket y + y.ofThoseNoncancelableOrGuaranteedRenewable
def denominator (y : ClassificationBook) :=
  lifeBucket y + y.unearnedAndUnpaidNotInLife + (y.otherRequiredReserves - y.noPermanentGuaranteeOther)

structure Company where
  insuranceIssuanceOrReinsuranceBusiness : Nat
  totalBusinessSameMeasure : Nat
  issuesQualifyingLifeOrNoncancelableHealth : Bool
  burialCompanyDirectMakerOrFuneralServices : Bool
  initialBook : ClassificationBook
  closingBook : ClassificationBook
  insuranceBusinessMeasureAndReserveKindsEstablished : Bool
  deriving Repr, ToJson, FromJson

inductive FederalClass where
  | outside | life | otherInsurance
  deriving Repr, DecidableEq, ToJson
def carrierOK (q : Company) :=
  q.insuranceBusinessMeasureAndReserveKindsEstablished &&
    q.insuranceIssuanceOrReinsuranceBusiness ≤ q.totalBusinessSameMeasure &&
    q.totalBusinessSameMeasure > 0 && classOK q.initialBook && classOK q.closingBook
def mostlyInsurance (q : Company) :=
  decide (2*q.insuranceIssuanceOrReinsuranceBusiness > q.totalBusinessSameMeasure)
def lifeMajority (q : Company) :=
  decide (2*(numerator q.initialBook + numerator q.closingBook) >
             denominator q.initialBook + denominator q.closingBook)
def category (q : Company) : FederalClass :=
  if !mostlyInsurance q then .outside
  else if q.issuesQualifyingLifeOrNoncancelableHealth && !q.burialCompanyDirectMakerOrFuneralServices &&
    lifeMajority q then .life else .otherInsurance
def nationwide : Article "US:816" := ⟨direct carrierOK category⟩

def calendarPeriod : Article "US:843" :=
  ⟨checked (fun _ : Bool => true) id (fun _ => "calendar")
      (fun _ => "consolidated return may follow parent under regulations")
      (fun consolidated => if consolidated then "consolidated return may follow parent under regulations"
        else "calendar") (fun _ _ => rfl)⟩
def secretaryMayAdjust (relatedOrAgency needsToReflectProperly determinesAvoidance : Bool) :=
  (relatedOrAgency && needsToReflectProperly) || determinesAvoidance
def reinsure : Article "US:845" :=
  ⟨direct (fun p : Bool × Bool × Bool => secretaryMayAdjust p.1 p.2.1 p.2.2)
    (fun p => (p.1 && p.2.1,p.2.2,"permission to allocate, recharacterize or adjust as authorized"))⟩

theorem life_class (q : Company) :
    category q = .life ↔ mostlyInsurance q = true ∧
      q.issuesQualifyingLifeOrNoncancelableHealth = true ∧
      q.burialCompanyDirectMakerOrFuneralServices = false ∧ lifeMajority q = true := by
  simp [category]; grind

structure Holder where
  descendedFromAssetOwnerOrSpouseIncludesAdoption : Bool
  spouseOfSuchDescendant : Bool
  nonCitizenSpouseOfAssetOwner : Bool
  insurerInterestBP : Nat
  additionalInsurerInterestOfCitizenSpouseBP : Nat
  relevantAssetInterestBP : Nat
  deriving Repr, ToJson, FromJson
def specified (p : Holder) :=
  p.insurerInterestBP > 0 && (p.descendedFromAssetOwnerOrSpouseIncludesAdoption ||
    p.spouseOfSuchDescendant || p.nonCitizenSpouseOfAssetOwner)
def acceptable (p : Holder) :=
  !specified p || p.insurerInterestBP+p.additionalInsurerInterestOfCitizenSpouseBP ≤
    p.relevantAssetInterestBP+200

structure Election where
  groupNetIncludingOwn : Nat
  groupDirectIncludingOwn : Nat
  aggregatedUnderlyingPolicyholderPremiums : List Nat
  interests : List Holder
  currentTimelyOrExistingElection : Bool
  revokeRequested : Bool
  revocationConsented : Bool
  groupFrontingSpecifiedAssetsAndAllIndirectInterestsChecked : Bool
  deriving Repr, ToJson, FromJson

def activeElection (x : Election) :=
  x.currentTimelyOrExistingElection && !(x.revokeRequested && x.revocationConsented)
def spread (x : Election) :=
  x.aggregatedUnderlyingPolicyholderPremiums.all
    (fun one => 5*one ≤ x.aggregatedUnderlyingPolicyholderPremiums.sum)
def capped2025 (x : Election) := decide (max x.groupNetIncludingOwn x.groupDirectIncludingOwn ≤ 2850000)
def alternative (x : Election) :=
  activeElection x && capped2025 x && (spread x || x.interests.all acceptable)
def electionOK (x : Election) (netWritten directWritten : Nat) :=
  x.groupFrontingSpecifiedAssetsAndAllIndirectInterestsChecked &&
    netWritten ≤ x.groupNetIncludingOwn && directWritten ≤ x.groupDirectIncludingOwn &&
    x.aggregatedUnderlyingPolicyholderPremiums.sum == max netWritten directWritten &&
    x.interests.all (fun h => h.relevantAssetInterestBP ≤ 10000 &&
      h.insurerInterestBP + h.additionalInsurerInterestOfCitizenSpouseBP ≤ 10000)
def regularNOLBridge (allYearsInclusive : List Bool) :=
  !allYearsInclusive.isEmpty && allYearsInclusive.all id

theorem group_cannot_split (q : Election)
    (h : q.groupNetIncludingOwn > 2850000 ∨ q.groupDirectIncludingOwn > 2850000) :
    alternative q = false := by simp [alternative,capped2025]; grind

theorem intervening_election (before after : List Bool) :
    regularNOLBridge (before++false::after) = false := by simp [regularNOLBridge]

def majorityDemo (reserve : Nat) (funeral := false) : Company :=
  let r := ClassificationBook.mk reserve 490000 0 10000 10000 0 0
  ⟨8,10,true,funeral,r,r,true⟩

end TaxLaw.Insurers
